module

public import JainFirst.Unconditional.MovingEndCoverage.FixedIncrementIndex
import all JainFirst.Unconditional.MovingEndCoverage.FixedIncrementIndex
public import JainFirst.Unconditional.MovingEndCoverage.FixedIncrementSymbolImage
import all JainFirst.Unconditional.MovingEndCoverage.FixedIncrementSymbolImage
public import JainFirst.Unconditional.MovingEndCoverage.CenteredIndex
import all JainFirst.Unconditional.MovingEndCoverage.CenteredIndex
import Lean

/-! Audit the three exact same-Q centered-index origins. The final theorem
consumes its literal phase-nonzero and same-map native-strip inputs; it does
not construct either input, a marked ray, or a weighted cut. -/

open Lean Meta Elab Command

/-- Check the compiled marked argument, not just the occurrence of its name. -/
private def checkSameQCenteredConclusion (type : Expr) : MetaM Unit := do
  Meta.forallTelescope type fun _ outer => do
    let c ← Meta.getFVarFromUserName `c
    let δ ← Meta.getFVarFromUserName `δ
    let d ← Meta.getFVarFromUserName `d
    let tail ← Meta.getFVarFromUserName `tail
    let eventArgs := outer.getAppArgs
    unless outer.getAppFn.constName? == some `Filter.Eventually && eventArgs.size == 3 &&
        eventArgs[2]!.getAppFn.constName? == some `Filter.atTop do
      throwError "Centered mark must be eventual on the original real neck tail"
    Meta.lambdaTelescope eventArgs[1]! fun lengths tailProp => do
      unless lengths.size == 1 do
        throwError "Centered mark must take exactly one outer neck parameter"
      let R := lengths[0]!
      Meta.forallTelescope tailProp fun binders mark => do
        unless binders.size == 5 do
          throwError "Centered mark must take start proof, both labelled paths, native v, and same-map receipt"
        let h := binders[0]!
        let i := binders[1]!
        let o := binders[2]!
        let v := binders[3]!
        let receipt ← Meta.inferType binders[4]!
        let eqArgs := receipt.getAppArgs
        unless receipt.getAppFn.constName? == some `Eq && eqArgs.size == 3 do
          throwError "Centered mark is missing the exact native-map equality"
        let nativeMap ← Meta.mkAppM `JainFirst.Floer.ContinuationStrip.map #[v]
        unless (← Meta.isDefEq eqArgs[1]! nativeMap) do
          throwError "Centered mark receipt does not have this literal native v on the left"
        let read := eqArgs[2]!
        let readArgs := read.getAppArgs
        unless read.getAppFn.constName? == some `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.read &&
            decide (readArgs.size ≥ 3) && readArgs[readArgs.size-3]! == tail &&
            readArgs[readArgs.size-2]! == R && readArgs[readArgs.size-1]! == h do
          throwError "Centered mark receipt must use the identical Q.read, outer neck and start proof"
        let markArgs := mark.getAppArgs
        let n := markArgs.size
        unless mark.getAppFn.constName? == some `JainFirst.Pairwise.NativeCylindricalSelectedComparison.AtMovingIndex && decide (n ≥ 8) do
          throwError "Final conclusion is not the original AtMovingIndex"
        unless markArgs[n-8]! == δ && markArgs[n-7]! == c && markArgs[n-6]! == d &&
            markArgs[n-4]! == i && markArgs[n-3]! == o && markArgs[n-2]! == v do
          throwError "Centered mark changed retained delta, fixed c, direction, full paths, or native v"
        let clock := markArgs[n-5]!
        let clockArgs := clock.getAppArgs
        unless clock.getAppFn.constName? == some `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.length &&
            decide (clockArgs.size ≥ 3) && clockArgs[clockArgs.size-3]! == tail &&
            clockArgs[clockArgs.size-2]! == R && clockArgs[clockArgs.size-1]! == h do
          throwError "Centered mark must use the actual solved Q.length on this same tail point"
        unless (← Meta.isDefEq markArgs[n-1]! (mkIntLit 0)) do
          throwError "Centered native mark is not index zero"

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingEndCoverage.FixedIncrementIndex,
    `JainFirst.Unconditional.MovingEndCoverage.FixedIncrementSymbolImage,
    `JainFirst.Unconditional.MovingEndCoverage.CenteredIndex]
  let heads : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_joint_and_fixedState_index,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.fixedIncrement_symbol_image,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_same_native_index_zero]
  let originsOfHeads : Array Nat := #[0, 1, 2]
  let privateTheorems : Array (Array Name) := #[
    #[
      `JainFirst.Unconditional.MovingEndCoverage.index_of_hyperplane_inclusion,
      `JainFirst.Unconditional.MovingEndCoverage.same_slice_isInvertible,
      `JainFirst.Unconditional.MovingEndCoverage.joint_and_state_index],
    #[],
    #[]]
  let localInstances : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQStateIndexLp,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQStateIndexFinite,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQStateIndexProper,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQStateIndexJet],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.fixedIncrementAssemblerLp,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.fixedIncrementAssemblerFinite,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.fixedIncrementAssemblerProper,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.fixedIncrementAssemblerJet],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQCenteredIndexTraceAtlas,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQCenteredIndexTraceManifold,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQCenteredIndexLp]]
  let contractHeads : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.state,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndFamilyAt.equation,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.sectionMap,
      `ContinuousLinearMap.IsFredholm,
      `ContinuousLinearMap.index,
      `fderiv],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.sectionMap,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube,
      `JainFirst.NativeInterface.V2.SpatialStripTube.shrink,
      `JainFirst.NativeInterface.V2.SpatialStripTube.core,
      `JainFirst.NativeInterface.V2.SpatialStripTube.shiftedPairFirstJet,
      `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.FrameImage.Represents,
      `JainFirst.Unconditional.ContinuationEndJets.ContinuationStripFullEndJets],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.length,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.read,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndFamilyAt.equation,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData,
      `JainFirst.Pairwise.NativeCylindricalSelectedComparison.AtMovingIndex,
      `JainFirst.Floer.ContinuationStrip]]
  let requiredCalls : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.joint_control,
      `JainFirst.Unconditional.MovingEndCoverage.Control.quadratic,
      `JainFirst.Unconditional.MovingEndInverse.inverse_on_physical_slice,
      `JainFirst.Unconditional.ContinuationCoherentCorrections.exists_newton_radius,
      `HasFDerivAt.le_of_lip'],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.increment_coefficients,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.increment_domain,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.physical,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.residual,
      `JainFirst.Unconditional.ContinuationBreakingFrames.core_of_native_of_readout,
      `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.displaced_image,
      `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.current_symbol,
      `JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointCoefficients_match_native],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_joint_and_fixedState_index,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.fixedIncrement_symbol_image,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.movingRelativeContinuation_fullEndJets_of_retainedRates,
      `JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingCoefficientPacket_native_fredholm_onto,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.adopt,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.selected_end_traces,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingReferenceReadout.actualLowerTangent,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingReferenceReadout.actualUpperTangent,
      `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.FrameImage.Represents.state_index]]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let exactStd (xs : Array Name) : Bool :=
    xs.size == allowed.size && allowed.all (fun n ↦ xs.contains n)
  let closed (e : Expr) : Bool := !e.hasMVar && !e.hasFVar && !e.hasLooseBVars
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) &&
        env.imports.any (fun i ↦ i.module == owner && i.importAll) do
      throwError m!"Missing original direct public/import-all moving-end centered-index origin: {owner}"
  let originOf (n : Name) : Option Name := do
    let idx ← fullEnv.getModuleIdxFor? n
    pure (fullEnv.header.moduleNames[idx.toNat]!)
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match originOf name with
    | some owner => if owners.contains owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  for owner in owners do
    unless names.any (fun name ↦ originOf name == some owner) do
      throwError m!"Empty moving-end centered-index declaration census for {owner}"

  let mut totalReachable : Array Name := #[]
  for i in [:heads.size] do
    let head := heads[i]!
    let ownerIndex := originsOfHeads[i]!
    let owner := owners[ownerIndex]!
    unless names.contains head && originOf head == some owner &&
        publicEnv.contains head && !isPrivateName head do
      throwError m!"Missing exact public same-Q centered-index theorem from {owner}: {head}"
    let info := (fullEnv.find? head).get!
    let proof ← match info with
      | .thmInfo thm => pure thm.value
      | _ => throwError m!"Wrong kernel kind for same-Q centered-index theorem: {head}"
    unless closed info.type && closed proof do
      throwError m!"Open same-Q centered-index theorem type or proof: {head}"
    let typeConstants := info.type.getUsedConstants
    for n in contractHeads[i]! do
      unless typeConstants.contains n do
        throwError m!"Missing same-Q centered-index contract constant in {head}: {n}"
    if i == 2 then
      liftTermElabM do checkSameQCenteredConclusion info.type
    if i == 0 then
      let q ← liftTermElabM do
        Meta.forallTelescope info.type fun _ e ↦ pure e.getAppFn.constName?
      unless q == some `Filter.Eventually do
        throwError "Numerical index must refer to a late-tail conclusion"
    -- Only same-origin proof/body edges contribute here. In particular a
    -- stock donor cannot supply a required call via unrelated imports.
    let mut pending : Array Name := #[head]
    let mut pos := 0
    let mut observed : Array Name := #[]
    while pos < pending.size do
      let n := pending[pos]!
      pos := pos + 1
      let some entry := fullEnv.find? n
        | throwError m!"Unresolvable moving-end centered-index proof edge from {head}: {n}"
      if let some body := entry.value? (allowOpaque := true) then
        let used := body.getUsedConstants
        for q in requiredCalls[i]! do
          if used.contains q && !observed.contains q then
            observed := observed.push q
        for q in names do
          if originOf q == some owner && used.contains q && !pending.contains q then
            pending := pending.push q
    for q in requiredCalls[i]! do
      unless observed.contains q do
        throwError m!"Missing exact reachable implementation/donor call from {head}: {q}"
    for q in privateTheorems[ownerIndex]! do
      unless pending.any (fun n ↦ isPrivateName n && privateToUserName n == q) do
        throwError m!"Missing exact reachable same-origin private proof from {head}: {q}"
    for n in pending do
      unless totalReachable.contains n do
        totalReachable := totalReachable.push n
    let renderedType ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (10000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr info.type).pretty (width := 1000000)
    if renderedType.contains '⋯' then
      throwError m!"Truncated full same-Q centered-index theorem type: {head}"
    let row := Json.mkObj [
      ("name", toJson head.toString),
      ("module", toJson owner.toString),
      ("kind", toJson "theorem"),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("proof_fingerprint", toJson ((hash proof).toNat)),
      ("contract_constants", toJson ((contractHeads[i]!).map Name.toString)),
      ("same_Q_mark_type_checked", toJson (i == 2)),
      ("required_calls", toJson ((requiredCalls[i]!).map Name.toString)),
      ("reachable_calls", toJson ((observed.qsort Name.quickLt).map Name.toString)),
      ("type", toJson renderedType)]
    logInfo m!"MOVING_END_SAME_Q_CENTERED_INDEX_PUBLIC {row.compress}"

  let mut seen : Array Name := #[]
  let mut authoredPrivate : Array Name := #[]
  let mut authoredInstances : Array Name := #[]
  let mut distinct : Array Name := #[]
  for n in names do
    if seen.contains n then
      throwError m!"Duplicate same-Q centered-index declaration: {n}"
    seen := seen.push n
    let info := (fullEnv.find? n).get!
    let body := info.value? (allowOpaque := true)
    unless closed info.type do
      throwError m!"Open same-Q centered-index type: {n}"
    if let some value := body then
      unless closed value do
        throwError m!"Open same-Q centered-index body: {n}"
    let some owner := originOf n | throwError m!"Missing declaration origin: {n}"
    let sourceName := if isPrivateName n then privateToUserName n else n
    let mut isAuthoredPrivate := false
    let mut isAuthoredInstance := false
    for i in [:owners.size] do
      if privateTheorems[i]!.contains sourceName then
        unless owner == owners[i]! && isPrivateName n && !publicEnv.contains n &&
            !authoredPrivate.contains sourceName do
          throwError m!"Wrong origin, visibility or duplication of private same-Q proof: {n}"
        match info with
        | .thmInfo _ => pure ()
        | _ => throwError m!"Wrong kernel kind for authored private same-Q proof: {n}"
        authoredPrivate := authoredPrivate.push sourceName
        isAuthoredPrivate := true
      if localInstances[i]!.contains sourceName then
        unless owner == owners[i]! && !authoredInstances.contains sourceName do
          throwError m!"Wrong origin or duplication of same-Q local instance: {n}"
        authoredInstances := authoredInstances.push sourceName
        isAuthoredInstance := true
    let axioms ← collectAxioms n
    if heads.contains n then
      unless exactStd axioms do
        throwError m!"Exact Std3 theorem guard mismatch: {n}"
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive axiom for same-Q centered-index declaration {n}: {axiomName}"
      unless distinct.contains axiomName do
        distinct := distinct.push axiomName
    let row := Json.mkObj [
      ("name", toJson n.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName n)),
      ("exported", toJson (publicEnv.contains n)),
      ("required_public", toJson (heads.contains n)),
      ("authored_private_theorem", toJson isAuthoredPrivate),
      ("authored_local_instance", toJson isAuthoredInstance),
      ("reached_from_public_proof", toJson (totalReachable.contains n)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("body_fingerprint", toJson (body.map (fun e ↦ (hash e).toNat))),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"MOVING_END_SAME_Q_CENTERED_INDEX_AXIOMS {row.compress}"
  for ps in privateTheorems do
    unless ps.all (fun p ↦ authoredPrivate.contains p) do
      throwError "Missing an authored private same-Q centered-index theorem"
  for ls in localInstances do
    unless ls.all (fun l ↦ authoredInstances.contains l) do
      throwError "Missing an authored local same-Q centered-index instance"
  unless exactStd distinct do
    throwError "The exhaustive same-Q centered-index axiom union is not Std3"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("module_order", toJson (owners.map Name.toString)),
    ("declarations", toJson seen.size),
    ("private", toJson ((seen.filter isPrivateName).size)),
    ("exported", toJson ((seen.filter publicEnv.contains).size)),
    ("required_public", toJson heads.size),
    ("required_theorems", toJson heads.size),
    ("literal_guard_heads", toJson heads.size),
    ("expanded_public_types", toJson heads.size),
    ("authored_private_theorems", toJson authoredPrivate.size),
    ("authored_local_instances", toJson authoredInstances.size),
    ("public_head_order", toJson (heads.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((distinct.qsort Name.quickLt).map Name.toString))]
  logInfo m!"MOVING_END_SAME_Q_CENTERED_INDEX_TOTAL {summary.compress}"


/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_joint_and_fixedState_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_joint_and_fixedState_index

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.fixedIncrement_symbol_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.fixedIncrement_symbol_image

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_same_native_index_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_same_native_index_zero
