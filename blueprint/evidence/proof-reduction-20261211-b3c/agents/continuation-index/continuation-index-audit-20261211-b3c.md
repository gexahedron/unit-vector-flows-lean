# Continuation/index reduction audit — UNDER REVIEW

Base: `5540b7a7cd6707adc3952da36af914702e7d9579`; active graph `blueprint/milestones.json`, 660 nodes / 52 Open; complete Open contracts in `blueprint/evidence/proof-reduction-20261211-b3c/base-frontier.json`. Read-only source review; no compilation, source edits, git mutation, external model, or Lake copy. All candidate routes below are UNDER REVIEW, not new mathematical or compiler acceptance. The old 1,297-node `blueprint/atomic/catalogue.json` was used only for historical records, never for the active counts.

## Result and accounting

**No new positive net Open reduction established in this lane.** Proposed retirements: 0. Added obligations: 0. Net reduction: 0. No consumer/dependency rewrite or obsolete-node closure is authorized by this audit. Preserve all literal original full-proof contracts, all nine fixed-K constructors, complete chord paths, fixed selected K/H members, common weight, coherent correction states and original character.

The raw coefficient sub-audit is `/private/tmp/continuation-index-raw-coefficients-20261211-b3c.md`. It independently reaches the same no-new-cut conclusion for end-complex comparison. A concrete evidence inconsistency involving parameter recovered index is recorded below; it is not reduction credit.

## 1. Uniform cylindrical energy directly; remove index hypotheses

Candidate: retire `continuation-maps--fixed-index-energy` by applying the already accepted cylindrical estimate to the full carrier, or retire the actual-index attachment because it seems needed only for energy.

Exact accepted source type: `JainFirst/Unconditional/CylindricalContinuationEnergy/Paper.lean:104–137`, `exists_common_cylindrical_continuation_energy_bound`, constructs one `C ≥ 0` covering both one-way directions and both relative orders, all complete endpoints and the specified parameter balls. Its conclusion is

```
u.energy ≤ 2*pi * sum_e ev(actualCollaredClass ... u ...) e + C
```

It is a degree-dependent bound, not an absolute bound on the full carrier. There is no uniform upper bound for the integral evaluation in its statement. The accepted estimate is for the literal full-product cylindrical target and moving tracks (`ContinuationStrip ((K forward).family.data c) (movingLowerTrack ...) ...`) and its `translatedData` H family. Eight compact constructors of `PaperContinuation` are not this type. All nine constructors are explicitly enumerated by `ContinuationEnergyConvergence/Paper.lean:80–89` and `97–155`.

The valid moving-only mathematical deduction is: in each nonempty fixed full-end, fixed-index fibre choose one reference solution v; actual same-end index–Maslov comparison gives `ind(u)-ind(v)=mu(Bu-Bv)=0`; the accepted actual Maslov/degree identity gives equality of the relevant integral degrees. Hence the displayed energy bound is constant in that fibre. Empty fibres are vacuous; finitely many endpoint fibres permit a maximum. This uses the same solution/class throughout. It neither supplies the compact class-to-area formula nor removes index geometry.

Direct consumers of the fixed-K energy action remain `parameter-convergence-topology`, `composition-preglue`, `index-one-broken-convergence`, and `breaking-sliced-inverse`. Actual-index also has five other direct consumers: parameter ordered levels, parameter bubble extraction, both chain-index identities, and bubble-negative-index. Thus removing an energy edge could not prune actual-index.

Cost if forced: at least one new full-chord compact physical-area/relative-index adapter, while the actual-index supplier remains. Retire 1 / add ≥1 → net ≤0. This is the precise previously rejected 920f external-reuse route; no new bridge was found.

## 2. Existing relative class-to-index/additivity on the same retained data

Candidate: retire both K/H chain-index identities by applying the same-end actual index formula and literal class addition.

Exact sources inspected:

* `ContinuationCollaredMaslov/Consumer.lean:137–150`, `originalCollared_geometric_contract`, produces a closed class difference and evaluates its actual geometric Maslov character. It assumes the same whole outer chords and equal end clocks; it does not assign an absolute Maslov number to an open strip.
* `ContinuationCollaredClass/RelativeClassDifference.lean:55–92` compares the original actual collared difference with independent late cap cuts. Its two cap records use **one original chart geometry pair**, transported along the exact endpoint-label equalities; constant full ends remain explicit at86–87.
* `ContinuationActualIndex/RetainedMovingKOriginalCollaredRelativeIndex.lean:82–131` is expressly an original ordered-pair relative formula. Both u0/u1 have identical `input.val output.val` at86–91. Its `hAnalytic` at110–118 still requires actual boundary real-form representatives, their relative phase loop, Fredholmness and `L0.index-L1.index=degree Theta`; the conclusion at131 transfers that to actual collared Maslov.
* `ContinuationActualIndex/RelativeActualCollaredEndFrames.lean:45–53` identifies inverse-gauge end paths when the **same face** already has the same physical end. Its next frame theorem at58–72 assumes a stationary full end and the exact product-rotation matrix. This is not a shared global cap/determinant choice across arbitrary differently ended levels.

Literal sewing is already rigorous: `Pairwise/HamiltonianImageContinuationWeights.lean:77–80` sews at the full middle Hamiltonian path, and146–152 proves

```
u.sewClass v = u.polygonClass + v.polygonClass.
```

But the sewn continuous map is not a solution of a single original K/H datum, so actual-index attachment cannot be instantiated at it without a new analytic/gluing argument. Different level endpoint pairs require compatible endpoint determinant/angle/cap models; the same-pair relative formula does not provide these by cancellation alone. This is exactly the 920f homotopy-weight review's rejected chain shortcut. Current lower-level source has not repaired its missing hypothesis.

Cost: one global same-map endpoint coherence theorem would itself have to cover the distinct compact K and moving H geometry and its analytic attachment. Counting that geometry as zero, or merely merging the two independent identities into a new broad record, is not a net reduction. No consumer rewrite is proposed; both original chain-index actions remain Open.

## 3. Direct action/energy identities avoid cap/class adapters

Candidate: bypass class geometry in fixed-index energy or derive eventual full class equality from total energy equality.

`Pairwise/HamiltonianImageContinuationClassArea.lean:157–184` proves

```
areaEvaluation(nativeClassUnrelabel u.polygonClass)
  = u.energy - (endIntegral Hp input - endIntegral Hm output)
      + integral(openStrip,D.curvature ...).
```

The type explicitly requires constant **whole** limiting chords (`hendMinus`, `hendPlus`, line171), one centered chart at each end, both flattened boundary labels (173–176), and exact chart symplectic forms (177–180). The special energy deviation estimate at215–240 repeats the constant-chord hypotheses at226. Full generally nonconstant compact Hamiltonian chords are not justified by their corner values. The pointwise/finite-rectangle continuation energy identity also contains area and curvature; bounded curvature alone does not bound arbitrary class area.

Scalar energy, Maslov and coefficient characters are not injective on the original full signed labelled class. Equal scalar values cannot replace its exact equality, moving-label transport, or cancellation of the actual intermediate caps.

Cost: the same nonconstant-full-end compact area adapter survives. Replacing the energy action by this adapter yields no reduction. This route does not close either class-conservation action or coherent-class addition.

## 4. Stronger already-needed same-map convergence yields class/coefficients

Candidate: use the accepted fixed-K physical-jet and total-energy results, or the stronger H class-extraction producer, to remove coherent class additions.

The accepted full-family fixed-K theorem is `ContinuationEnergyConvergence/Paper.lean:97–155`, applied to the caller's literal `RetainedPaperFrames T`. Its exact negative type at `FamilyContract.lean:55–76` quantifies over the same original regional state family, zero equation, exponential correction bound, recovery, physical equation and integrability, and concludes only

```
Tendsto (energy(nativeRecovery ... R)) atTop (nhds (E(w)+E(u))).
```

No integral class conclusion is hidden in this type. `ContinuationJets/Paper.lean:173–180` likewise concludes the original local all-chart-jet convergence, not a global labelled homotopy or class equality.

A useful **partial, net-zero** compact calculation is available on the same data. The radial tube homotopy `ContinuationNativeClassLocalConstancy/Class.lean:38–66` shows `class(g_R)=class(U_R)` for any original regional state, retaining every full end path and boundary side. `ContinuationPreglueClass/NegativeCompactReadout.lean:45–85` and `PositiveCompactReadout.lean:45–85` give the preglue class as the signed component sum for compact fixed pairs with the supplied retracts and original full chords. Their proof uses the original explicit length reparametrization, close literal sewing, fixed-end labelled homotopy and `sewClass_eq_add`. No energy/index inference is used.

This does not retire the all-nine K node: the `CompactReadout` theorems require `[CompactSpace M]` and genuine fixed labels. The moving target is noncompact and its analytic lower track varies. Its original installed class is in the enlarged coefficient lower support. `ContinuationLevelClass/MovingCoefficientRetracts.lean:132–159` constructs suitable coefficient retracts, but it does not itself prove the moving preglue-to-sewing comparison or apply it to the retained moving correction readout.

Similarly, `parameter-limit-classes` preserves its selected extracted levels and accounts for **all** bubble/neck classes. To use it on raw gluing recoveries one must first prove their required energy bound, identify their extraction with the original prescribed component list, exclude additional neck levels/bubbles, and retain the same class/cap attachment. All-jets on fixed component compacts alone does not discharge those premises. A route through `parameter-limit-energy` would invoke its original class/bubble-exclusion inputs; those cannot be silently assumed while proving the class-addition result. Any circular use is impermissible.

Conservative cost if forced: a moving K preglue-class application plus H composition and H end-breaking same-map sewn-square comparisons (at least three actual attachments) to retire two class-addition nodes → no positive net. Neither class-addition action is narrowed to character evaluation or just a compact branch.

## 5. Raw native coefficients avoid finite-operator replacement

This route is already adopted in 980c. See the child report for exact types and independent full-carrier check. `FiniteWeightedBoundary.lean:35–43,155–166,233–247` works with rectangular complete native count fibres and uses no square-zero/HomologicalComplex hypothesis. It proves literal original chain/homotopy equations by finite sigma/product sums under the exact boundary equivalence and weight readback. The conjugation results retain the same intermediate linear equivalence.

The surviving strict end action is independent: `EndBlocks/Main.lean:848–854` sets its stage datum literally to `Q.data p (s',false)`, whereas the required source operator uses the separately originally selected `P.data s'`. Neither a complete-fibre reindexing nor same-Hamiltonian coefficient conjugation changes that datum. `RawFiniteStageCountEndpoint.lean:35–43` continues to require strict `EdgeComparison` on the same selected ordinary-stage operators.

Cost: native P–Q endpoint comparison remains. Existing `RetractedEdgeComparison` only exposes four concrete counted retractions as inputs; it is no native solution of those inputs and changes the strict endpoint contract. No new cut.

## 6. Creative alternative: recover index analytically from the sliced inverse

This avoids the rejected coefficient-class shortcut and is already the correct original route. Let D be the derivative at the retained preglue and K_R the original codimension-one phase kernel. If `D|K_R` is an isomorphism, the direct sum with a one-dimensional complement makes D Fredholm of index1. The original C1-small correction keeps that Fredholm index; finally the state derivative must be identified with the original retained continuation chart at the identical physical recovery and original delta.

`Native/StripAnalysis/SliceIndex.lean:32–52` rigorously gives the same-operator slice index identity when the normalized kernel vector and Fredholmness are supplied. It does not construct the required original continuation chart transfer. `Pairwise/NativeSelectedContinuationRegularityData.lean:55–99` spells out the original chart's coefficient, full residual, nativeDomain and zero-homeomorphism clauses, and `NativeRegularAt:106–117` retains the literal derivative/index witness. Onto-only chart transfer does not imply equality of these indices; picking an arbitrary section record is no substitute for original native geometry.

The still-Open recovered-index action already explicitly requires these exact steps. A new small chart-transfer adapter would replace one Open action with at least one Open action; no net decrease. No recentering theorem supplying all these clauses on the original retained recovery was found.

## 7. Creative alternative: infer index from scalar coefficient classes by label retraction

The actual type mismatch is explicit. `ContinuationMovingCoefficientLabels/OriginalContract.lean:249–258` and286–295 identify the installed K/H classes with signed squares in the same enlarged coefficient label `Low` (all planar profiles fit). `ContinuationCollaredClass/ActualTransverseCorrection.lean:129–134` instead defines `actualCollaredClass` over the genuine fixed Lagrangian graph label `cobordismFixedBoundaryLower W.outgoingProfile L`.

The latter-to-former inclusion being a plausible homotopy equivalence of lower carriers does not alone give the needed theorem on this project's open-square class quotient and actual collar/cap corrections. No accepted injectivity/lift formula for the required *closed class differences* was located. A new chain-level comparison plus actual collared-square readback is a real adapter. It cannot be treated as the existing coefficient retract theorem, whose conclusion is neighborhood retraction, not class-map injectivity.

Retire recovered-index-one1 / add bridge ≥1 → net ≤0. H parameter class addition has three distinct faces and its original joint derivative/topology attachment must also remain.

## Concrete evidence inconsistency: parameter recovered-index sentence

The current evidence prose for `capped-weights--continuation-parameter-class-addition` says:

> Existing parameter-chain-index-identity then gives state index0 from (-1)+1; adjoining actual tau gives joint index1 in the ORIGINAL jointly open native homeomorphism gate. No new recovered-index action is charged.

Its own statement only concludes addition of original coefficient-labelled classes on the same raw recoveries. Without the exact graph-labelled/collared class bridge above, the inference repeats the fixed-K shortcut explicitly withdrawn in `proof-reduction-920f/fixed-k-review.md` Section B and `homotopy-weight-review.md` (separate index candidate). The H theorem `retainedH_originalClass` confirms this is the same coefficient label, not a repaired index bridge.

This report proposes **no status change** and does not conclude the H collar index is false. It identifies an unsupported route in the evidence sentence. Preserve/restore the original analytic route: sliced inverse of the actual state-plus-tau derivative, finite-codimension index, small-C1 continuation to the same corrected zero, and actual original joint-native-chart transfer. The independent referee should check whether this full route is already retained in the consumers before any metadata edit. No new Open reduction should be claimed from the coefficient-class inference.

## Exact preservation instruction

Keep active, at original scope: actual-index-attachment; fixed-K fixed-index-energy; both full chain-index identities; both class-conservation producers; both coherent class-addition actions; fixed-K recovered-index-one; identify-end-complexes; joint--edge-comparison. No old node is closed, no prerequisites are dropped, and no existing accepted deduction is counted a second time. Mathematical useful partial branches above remain partial. All findings await the parent's independent referee.
