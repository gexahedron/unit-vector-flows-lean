module

public import JainFirst.Validation.OriginalCompactFiniteMeasuredNoLoss
import all JainFirst.Validation.OriginalCompactFiniteMeasuredNoLoss
import Lean

/-! Audit the original finite source-minus-one theorem and every owned declaration.
Check the actual limiting neck, measured principal row, original sequence and
the cleared observation. This does not construct a limit row or any cut. -/

open Lean Elab Command

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.OriginalCompactFiniteMeasuredNoLoss]
  let heads : Array Name := #[`JainFirst.Unconditional.CompactRelativeEnergy.finite_measured_neg_one_no_loss]
  let contractHeads : Array (Array Name) := #[#[
    `JainFirst.Unconditional.CompactRelativeEnergy.Measured,
    `JainFirst.Unconditional.RelativeParameterRegularity.CompactFibreRegular,
    `JainFirst.Unconditional.MovingHomotopyLevels.Extra,
    `JainFirst.Unconditional.MovingHomotopyLevels.Profile,
    `JainFirst.Unconditional.MovingEndInverse.Seen,
    `JainFirst.Floer.ContinuationStrip.energy,
    `Filter.Tendsto]]
  let requiredCalls : Array (Array Name) := #[#[
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.finite_limit_on_matched_levels,
    `JainFirst.Unconditional.RelativeParameterRegularity.compact_finite_neck_state_index_lower_bound,
    `JainFirst.Unconditional.RelativeParameterRegularity.compact_relative_matched_index,
    `JainFirst.Unconditional.RelativeParameterRegularity.compact_identity_stationary_of_measured_zero,
    `JainFirst.Unconditional.MovingEndInverse.seen_energy_le,
    `JainFirst.Unconditional.MovingEndInverse.index_single,
    `JainFirst.Unconditional.MovingEndInverse.clear_principal,
    `JainFirst.Unconditional.MovingEndInverse.no_far_payment,
    `JainFirst.Unconditional.MovingEndInverse.principal_vanishing]]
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
  let directEdges : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module,i.isExported,i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactFiniteMeasuredNoLoss,true,false),
    (`JainFirst.Validation.OriginalCompactFiniteMeasuredNoLoss,false,true),(`Lean,false,false)]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactFiniteMeasuredNoLossAudit &&
      fullEnv.header.isModule && directEdges env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Wrong finite source-minus-one audit module or direct import roster"
  let expectedSource : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactMatchedCorrectionLimits,true,false),
    (`JainFirst.Validation.OriginalCompactIdentityFaceConverse,true,false),
    (`JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound,true,false),
    (`JainFirst.Unconditional.CompactRelativeEnergy.Energy,true,false),
    (`JainFirst.Unconditional.MovingEndInverse.Numeric,true,false),
    (`JainFirst.Unconditional.MovingEndInverse.Clear,true,false),
    (`JainFirst.Floer.ContinuationStationaryChord,true,false),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Centres,false,true),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Profile,false,true),
    (`JainFirst.Unconditional.FixedContinuationEnergy.SignedClass,false,true),
    (`JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection,false,true),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative,false,true),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier,false,true),
    (`JainFirst.Floer.ContinuationCore,false,true),
    (`JainFirst.Floer.ContinuationEnergy,false,true),
    (`JainFirst.Floer.SignedSquareClassCore,false,true),
    (`JainFirst.Floer.StripClassCore,false,true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction,false,true),
    (`JainFirst.Floer.StripCore,false,true),
    (`JainFirst.Floer.StripDomain,false,true),
    (`JainFirst.NativeInterface.V2.Strips,false,true),
    (`JainFirst.NativeInterface.V2.Application,false,true),
    (`Mathlib.Tactic.Ring,false,false)]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) &&
        env.imports.any (fun i ↦ i.module == owner && i.importAll) do
      throwError m!"Missing direct public/import-all support origin: {owner}"
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Missing complete finite source-minus-one module data: {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    let effective := fullEnv.header.modules[idx.toNat]!
    unless effective.module == owner && effective.isExported && effective.importAll &&
        effective.hasData && data.isModule && directEdges data.imports == expectedSource &&
        !(data.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
      throwError m!"Wrong exact finite source-minus-one implementation imports: {owner}"
  let originOf (n : Name) : Option Name := do
    let idx ← fullEnv.getModuleIdxFor? n
    pure (fullEnv.header.moduleNames[idx.toNat]!)
  let names := (fullEnv.constants.fold (init := #[]) fun acc n _ ↦
    match originOf n with
    | some owner => if owners.contains owner then acc.push n else acc
    | none => acc).qsort Name.quickLt
  for owner in owners do
    unless names.any (fun n ↦ originOf n == some owner) do
      throwError m!"Empty support-origin declaration census: {owner}"
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Missing finite source-minus-one origin table: {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    let owned := (names.filter (fun n ↦ originOf n == some owner)).qsort Name.quickLt
    unless owned == data.constNames.qsort Name.quickLt &&
        data.constNames == data.constants.map (fun info ↦ info.name) do
      throwError m!"Incomplete finite source-minus-one origin census: {owner}"
  let mut allReachable : Array Name := #[]
  for i in [:heads.size] do
    let head := heads[i]!
    let owner := owners[i]!
    unless names.contains head && originOf head == some owner &&
        publicEnv.contains head && !isPrivateName head do
      throwError m!"Missing exact public theorem at its support origin: {head}"
    let info := (fullEnv.find? head).get!
    let proof ← match info with
      | .thmInfo thm => pure thm.value
      | _ => throwError m!"Support head is not a theorem: {head}"
    unless closed info.type && closed proof do
      throwError m!"Open theorem type or proof: {head}"
    let typeConstants := info.type.getUsedConstants
    for n in contractHeads[i]! do
      unless typeConstants.contains n do
        throwError m!"Missing exact support-contract constant in {head}: {n}"
    liftTermElabM do
      Meta.forallTelescope info.type fun bs body ↦ do
        let named (name : Name) : MetaM Expr := do
          for x in bs do
            if (← x.fvarId!.getDecl).userName == name then
              return x
          throwError m!"Missing original finite no-loss binder: {name}"
        let requireEq (label : String) (actual expected : Expr) : MetaM Unit := do
          unless ← Meta.isDefEq actual expected do
            throwError m!"Wrong original finite no-loss expression: {label}"
        let fromEnd (e : Expr) (k : Nat) : Expr :=
          e.getAppArgs[e.getAppArgs.size - k]!
        let split (e : Expr) : MetaM (Expr × Expr) := do
          unless e.isAppOf `And do
            throwError "Missing original finite-limit conclusion"
          return (fromEnd e 2, fromEnd e 1)
        let count ← named `N
        let limit ← named `τ
        let times ← named `T
        let chosen ← named `F
        let chartMark ← named `hk
        let source ← named `u
        let observedInput ← named `hseen
        let rows ← named `W
        let input ← named `inp
        let output ← named `out
        let grades ← named `k
        let qf ← named `Qf
        let qr ← named `Qr
        let bf ← named `bf
        let br ← named `br
        let fixed ← named `c
        let lower ← named `L₀
        let upper ← named `L₁
        let confirmedLimit ← named `ht
        let sourceMark ← named `hu
        let low ← named `low
        let high ← named `high
        let delta ← named `δ
        let seq ← Meta.mkAppM `JainFirst.Unconditional.MovingHomotopyLevels.Extra.seq #[chosen]
        let zero ← Meta.mkNumeral (← Meta.inferType limit) 0
        let (pos, tail) ← split body
        let (grade, tail) ← split tail
        let (_, tail) ← split tail
        let (energy, tail) ← split tail
        let (cleared, _) ← split tail
        requireEq "positive original limiting neck" pos (← Meta.mkAppM `LT.lt #[zero, limit])
        unless grade.isAppOf `Eq do
          throwError "Missing exact equality of the original central grade"
        let lhs := fromEnd grade 2
        unless lhs.getAppFn == grades && lhs.getAppArgs.size == 1 do
          throwError "The conclusion reselects the central grade"
        let mainTag := fromEnd lhs 1
        let fin ← Meta.mkAppM `Fin #[count]
        let rank ← Meta.mkAppM `Sum #[mkConst `Unit, fin]
        requireEq "original Unit plus auxiliary index" (← Meta.inferType mainTag) rank
        unless mainTag.isAppOf `Sum.inl do
          throwError "The conclusion is not about the original principal row"
        requireEq "literal main tag" (fromEnd mainTag 1) (mkConst `Unit.unit)
        let one ← Meta.mkNumeral (mkConst `Int) 1
        let negOne ← Meta.mkAppM `Neg.neg #[one]
        requireEq "principal grade minus one" (fromEnd grade 1) negOne
        let centralRow := mkApp rows mainTag
        let i := mkApp input mainTag
        let o := mkApp output mainTag
        let datum ← Meta.mkAppM `JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData
          #[qf, qr, bf, br, limit, fixed]
        let rowType ← Meta.inferType centralRow
        unless rowType.isAppOf `JainFirst.Floer.ContinuationStrip do
          throwError "Missing actual completed continuation strip at the principal tag"
        requireEq "same fixed-c limiting datum" (fromEnd rowType 5) datum
        Meta.lambdaTelescope (fromEnd rowType 4) fun _ rail ↦
          requireEq "original lower rail" rail lower
        Meta.lambdaTelescope (fromEnd rowType 3) fun _ rail ↦
          requireEq "original upper rail" rail upper
        requireEq "full principal input path" (fromEnd rowType 2) (← Meta.mkAppM `Subtype.val #[i])
        requireEq "full principal output path" (fromEnd rowType 1) (← Meta.mkAppM `Subtype.val #[o])
        let localMark ← Meta.inferType (mkApp chartMark mainTag)
        requireEq "same principal measured strip and original grade" localMark
          (← Meta.mkAppM `JainFirst.Unconditional.CompactRelativeEnergy.Measured
            #[low, high, qf, qr, bf, br, fixed, delta, i, o, limit, centralRow, lhs])
        Meta.forallTelescope (← Meta.inferType sourceMark) fun ns measured ↦ do
          unless ns.size == 1 && measured.isAppOf `JainFirst.Unconditional.CompactRelativeEnergy.Measured do
            throwError "Missing original source grade"
          requireEq "source neck" (fromEnd measured 3) (mkApp times ns[0]!)
          requireEq "source strip" (fromEnd measured 2) (mkApp source ns[0]!)
          requireEq "source grade minus one" (fromEnd measured 1) negOne
        let timeLimit ← Meta.inferType confirmedLimit
        unless timeLimit.isAppOf `Filter.Tendsto && energy.isAppOf `Filter.Tendsto do
          throwError "Missing original finite neck or energy convergence"
        let clock ← Meta.withLocalDeclD `n (mkConst `Nat) fun n ↦
          Meta.mkLambdaFVars #[n] (mkApp times (mkApp seq n))
        requireEq "source lengths on F.seq" (fromEnd timeLimit 3) clock
        requireEq "same length limit" (fromEnd timeLimit 1) (← Meta.mkAppM `nhds #[limit])
        let sourceEnergy ← Meta.withLocalDeclD `n (mkConst `Nat) fun n ↦ do
          let E ← Meta.mkAppM `JainFirst.Floer.ContinuationStrip.energy #[mkApp source (mkApp seq n)]
          Meta.mkLambdaFVars #[n] E
        requireEq "source energies on F.seq" (fromEnd energy 3) sourceEnergy
        let centralEnergy ← Meta.mkAppM `JainFirst.Floer.ContinuationStrip.energy #[centralRow]
        requireEq "energy limit on the very same central row" (fromEnd energy 1)
          (← Meta.mkAppM `nhds #[centralEnergy])
        let observed ← Meta.inferType (mkApp observedInput mainTag)
        let seenHead := `JainFirst.Unconditional.MovingEndInverse.Seen
        unless observed.isAppOf seenHead && cleared.isAppOf seenHead &&
            decide (10 ≤ observed.getAppArgs.size) && observed.getAppArgs.size == cleared.getAppArgs.size do
          throwError "Missing corresponding original and cleared observations"
        requireEq "same original observation source" (fromEnd cleared 10) source
        requireEq "same original observation subsequence" (fromEnd cleared 9) seq
        requireEq "same physical observation centre" (fromEnd cleared 8)
          (← Meta.mkAppM `JainFirst.Unconditional.MovingHomotopyLevels.Extra.all #[chosen, mainTag])
        requireEq "same completed observation row" (fromEnd cleared 1) centralRow
        let originalZ ← named `Z
        requireEq "original observed punctures on the same row" (fromEnd observed 7) (mkApp originalZ mainTag)
        let z := fromEnd cleared 7
        let ztype ← Meta.inferType z
        unless ztype.isAppOf `Finset do
          throwError "Missing cleared finite puncture set"
        let empty ← Meta.mkAppOptM `EmptyCollection.emptyCollection #[some ztype, none]
        requireEq "cleared observation excludes no points" z empty
    let mut pending : Array Name := #[head]
    let mut pos := 0
    let mut observed : Array Name := #[]
    while pos < pending.size do
      let n := pending[pos]!
      pos := pos + 1
      let some entry := fullEnv.find? n
        | throwError m!"Unresolvable same-origin support edge: {n}"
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
        throwError m!"Missing same-origin reachable stock call from {head}: {q}"
    for n in pending do
      unless allReachable.contains n do
        allReachable := allReachable.push n
    let renderedType ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (10000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr info.type).pretty (width := 1000000)
    if renderedType.contains '⋯' then
      throwError m!"Truncated full support theorem type: {head}"
    let row := Json.mkObj [
      ("name", toJson head.toString),
      ("module", toJson owner.toString),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("proof_fingerprint", toJson ((hash proof).toNat)),
      ("contract_constants", toJson ((contractHeads[i]!).map Name.toString)),
      ("required_calls", toJson ((requiredCalls[i]!).map Name.toString)),
      ("reachable_calls", toJson ((observed.qsort Name.quickLt).map Name.toString)),
      ("type", toJson renderedType)]
    logInfo m!"COMPACT_FINITE_MEASURED_NO_LOSS_PUBLIC {row.compress}"
  let mut seen : Array Name := #[]
  let mut distinct : Array Name := #[]
  for n in names do
    if seen.contains n then
      throwError m!"Duplicate support-origin declaration: {n}"
    seen := seen.push n
    let info := (fullEnv.find? n).get!
    let body := info.value? (allowOpaque := true)
    if info.isUnsafe || info.isPartial || kindOf info == "axiom" then
      throwError m!"Unsafe, partial or axiomatic finite source-minus-one origin declaration: {n}"
    unless kindOf info == "theorem" || kindOf info == "definition" || kindOf info == "opaque" do
      throwError m!"Unexpected primitive or inductive finite source-minus-one declaration: {n}"
    unless body.isSome do
      throwError m!"Missing finite source-minus-one origin body: {n}"
    unless closed info.type do
      throwError m!"Open support-origin declaration type: {n}"
    if let some value := body then
      unless closed value do
        throwError m!"Open support-origin declaration body: {n}"
    let axioms ← collectAxioms n
    if heads.contains n then
      unless exactStd axioms do
        throwError m!"Exact Std3 guard mismatch: {n}"
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive axiom in support origin {n}: {axiomName}"
      unless distinct.contains axiomName do
        distinct := distinct.push axiomName
    let some owner := originOf n | throwError m!"Missing support origin: {n}"
    let row := Json.mkObj [
      ("name", toJson n.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName n)),
      ("exported", toJson (publicEnv.contains n)),
      ("required_public", toJson (heads.contains n)),
      ("reached_from_public_proof", toJson (allReachable.contains n)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("body_fingerprint", toJson (body.map (fun e ↦ (hash e).toNat))),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_FINITE_MEASURED_NO_LOSS_AXIOMS {row.compress}"
  unless exactStd distinct do
    throwError "The exhaustive support-origin axiom union is not Std3"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("implementation_edges", toJson expectedSource.size),
    ("module_order", toJson (owners.map Name.toString)),
    ("declarations", toJson seen.size),
    ("private", toJson ((seen.filter isPrivateName).size)),
    ("exported", toJson ((seen.filter publicEnv.contains).size)),
    ("required_public", toJson heads.size),
    ("literal_guard_heads", toJson heads.size),
    ("expanded_public_types", toJson heads.size),
    ("authored_private_theorems", toJson (0 : Nat)),
    ("authored_local_instances", toJson (0 : Nat)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((distinct.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_FINITE_MEASURED_NO_LOSS_TOTAL {summary.compress}"

/-- info: 'JainFirst.Unconditional.CompactRelativeEnergy.finite_measured_neg_one_no_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactRelativeEnergy.finite_measured_neg_one_no_loss
