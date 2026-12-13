module

public import JainFirst.Unconditional.MovingEndCoverage.WeakEquation
import all JainFirst.Unconditional.MovingEndCoverage.WeakEquation
public import JainFirst.Unconditional.MovingEndCoverage.NativeRecovery
import all JainFirst.Unconditional.MovingEndCoverage.NativeRecovery
import Lean

/-! The chosen original moving-end tail supplies a weak solution at its
actual displaced neck and a genuine same-map finite-energy native reading
in both signs. Centered index, branch continuity and weighted cut are not
claimed or audited here. -/

open Lean Elab Command

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingEndCoverage.WeakEquation,
    `JainFirst.Unconditional.MovingEndCoverage.NativeRecovery]
  let heads : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_negative,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_positive]
  let originsOfHeads : Array Nat := #[0, 1, 1]
  let privateTheorems : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.fixedIncrement_coreReadout],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.signed_preglue_longitudinal_two,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.nativeAt_same_weak]]
  let localInstances : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.actualWeakLp,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.actualWeakFinite,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.actualWeakProper,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.actualWeakJet],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQNativeLp,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.sameQNativeFinite]]
  let contractHeads : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.state,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndFamilyAt.equation,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube,
      `JainFirst.NativeInterface.V2.SpatialStripTube.fullBoundedValue,
      `JainFirst.NativeInterface.V2.SpatialStripTube.coordinateWeakDerivative,
      `JainFirst.NativeInterface.V2.SpatialStripTube.continuationPrincipalInFrame,
      `JainFirst.NativeInterface.V2.SpatialStripTube.continuationZerothResidualInFrame],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.length,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.read,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.profile,
      `JainFirst.Floer.ContinuationStrip,
      `JainFirst.Unconditional.ContinuationEndJets.ContinuationStripFullEndJets,
      `JainFirst.Unconditional.ContinuationBreakingPreglue.negativeBreakingPreglue,
      `JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.length,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.read,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.profile,
      `JainFirst.Floer.ContinuationStrip,
      `JainFirst.Unconditional.ContinuationEndJets.ContinuationStripFullEndJets,
      `JainFirst.Unconditional.ContinuationBreakingPreglue.positiveBreakingPreglue,
      `JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt]]
  let requiredCalls : Array (Array Name) := #[
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.residual,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.increment_match,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.increment_coefficients,
      `JainFirst.NativeInterface.V2.SpatialStripTube.exists_uniform_spatialStripTube_value_norm,
      `JainFirst.NativeInterface.V2.SpatialStripTube.frame_continuationResidual_eq_coefficients,
      `JainFirst.Unconditional.MovingEndCoverage.close_factor,
      `JainFirst.Analysis.sub_eq_fiberHadamardFactor_apply],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment,
      `JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_smooth,
      `JainFirst.NativeInterface.V2.SpatialStripTube.continuation_value_smooth_of_physicalSmooth,
      `JainFirst.NativeInterface.V2.SpatialStripTube.continuation_memLp_physicalLongitudinal_anchored_two,
      `JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationCoefficients,
      `JainFirst.NativeInterface.V2.SpatialStripTube.frame_continuationResidual_eq_coefficients,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_ends,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_sides,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.memLp_longitudinal_of_equal_tails,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_local_tails,
      `JainFirst.Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at,
      `JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.longitudinal,
      `JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.of_eventually_equal,
      `JainFirst.Analysis.memLp_strip_of_exp_decay,
      `JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.at_length],
    #[
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment,
      `JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_smooth,
      `JainFirst.NativeInterface.V2.SpatialStripTube.continuation_value_smooth_of_physicalSmooth,
      `JainFirst.NativeInterface.V2.SpatialStripTube.continuation_memLp_physicalLongitudinal_anchored_two,
      `JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationCoefficients,
      `JainFirst.NativeInterface.V2.SpatialStripTube.frame_continuationResidual_eq_coefficients,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_ends,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_sides,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.memLp_longitudinal_of_equal_tails,
      `JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_local_tails,
      `JainFirst.Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at,
      `JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.longitudinal,
      `JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.of_eventually_equal,
      `JainFirst.Analysis.memLp_strip_of_exp_decay,
      `JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.at_length]]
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
      throwError m!"Missing original direct public/import-all moving-end recovery origin: {owner}"
  let originOf (n : Name) : Option Name := do
    let idx ← fullEnv.getModuleIdxFor? n
    pure (fullEnv.header.moduleNames[idx.toNat]!)
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match originOf name with
    | some owner => if owners.contains owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  for owner in owners do
    unless names.any (fun name ↦ originOf name == some owner) do
      throwError m!"Empty moving-end recovery declaration census for {owner}"

  let mut totalReachable : Array Name := #[]
  for i in [:heads.size] do
    let head := heads[i]!
    let ownerIndex := originsOfHeads[i]!
    let owner := owners[ownerIndex]!
    unless names.contains head && originOf head == some owner &&
        publicEnv.contains head && !isPrivateName head do
      throwError m!"Missing exact public same-Q recovery theorem from {owner}: {head}"
    let info := (fullEnv.find? head).get!
    let proof ← match info with
      | .thmInfo thm => pure thm.value
      | _ => throwError m!"Wrong kernel kind for same-Q recovery theorem: {head}"
    unless closed info.type && closed proof do
      throwError m!"Open same-Q recovery theorem type or proof: {head}"
    let typeConstants := info.type.getUsedConstants
    for n in contractHeads[i]! do
      unless typeConstants.contains n do
        throwError m!"Missing same-Q recovery contract constant in {head}: {n}"
    let quantifier ← liftTermElabM do
      Meta.forallTelescope info.type fun _ body ↦ pure body.getAppFn.constName?
    unless quantifier == some `Filter.Eventually do
      throwError m!"Same-Q recovery requires a late-tail conclusion, not a reselected state: {head}"
    if i == 1 && typeConstants.contains `JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt then
      throwError "Negative recovery has a positive preglue certificate"
    if i == 2 && typeConstants.contains `JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt then
      throwError "Positive recovery has a negative preglue certificate"

    -- Only same-origin proof/body edges contribute here. In particular a
    -- stock donor cannot supply a required call via unrelated imports.
    let mut pending : Array Name := #[head]
    let mut pos := 0
    let mut observed : Array Name := #[]
    while pos < pending.size do
      let n := pending[pos]!
      pos := pos + 1
      let some entry := fullEnv.find? n
        | throwError m!"Unresolvable moving-end recovery proof edge from {head}: {n}"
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
      throwError m!"Truncated full same-Q recovery theorem type: {head}"
    let row := Json.mkObj [
      ("name", toJson head.toString),
      ("module", toJson owner.toString),
      ("kind", toJson "theorem"),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("proof_fingerprint", toJson ((hash proof).toNat)),
      ("contract_constants", toJson ((contractHeads[i]!).map Name.toString)),
      ("required_calls", toJson ((requiredCalls[i]!).map Name.toString)),
      ("reachable_calls", toJson ((observed.qsort Name.quickLt).map Name.toString)),
      ("type", toJson renderedType)]
    logInfo m!"MOVING_END_SAME_Q_RECOVERY_PUBLIC {row.compress}"

  let mut seen : Array Name := #[]
  let mut authoredPrivate : Array Name := #[]
  let mut authoredInstances : Array Name := #[]
  let mut distinct : Array Name := #[]
  for n in names do
    if seen.contains n then
      throwError m!"Duplicate same-Q recovery declaration: {n}"
    seen := seen.push n
    let info := (fullEnv.find? n).get!
    let body := info.value? (allowOpaque := true)
    unless closed info.type do
      throwError m!"Open same-Q recovery type: {n}"
    if let some value := body then
      unless closed value do
        throwError m!"Open same-Q recovery body: {n}"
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
        throwError m!"Unexpected recursive axiom for same-Q recovery declaration {n}: {axiomName}"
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
    logInfo m!"MOVING_END_SAME_Q_RECOVERY_AXIOMS {row.compress}"
  for ps in privateTheorems do
    unless ps.all (fun p ↦ authoredPrivate.contains p) do
      throwError "Missing an authored private same-Q recovery theorem"
  for ls in localInstances do
    unless ls.all (fun l ↦ authoredInstances.contains l) do
      throwError "Missing an authored local same-Q recovery instance"
  unless exactStd distinct do
    throwError "The exhaustive same-Q recovery axiom union is not Std3"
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
  logInfo m!"MOVING_END_SAME_Q_RECOVERY_TOTAL {summary.compress}"

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_negative

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_positive
