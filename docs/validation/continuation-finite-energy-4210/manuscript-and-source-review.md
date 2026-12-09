# Continuation finite energy: manuscript and source correspondence review

Reviewer: session `4210bf4b8e60`, subagent `paper_review`. Review date: 9 December 2026.

## Verdict and review scope

**The inspected source matches the original finite-energy action, as an implication from its unchanged correction, smooth-recovery and physical-equation predecessors. No manuscript amendment is required for this step. Compiler acceptance and independent executable-evidence acceptance remain pending at this review snapshot.**

This reviewer independently read `PreglueLp.lean`, `PreglueComponents.lean`, `Paper.lean`, the original selected-family and frame definitions, the original action record, and the relevant manuscript discussion. This reviewer authored `FramedEnergy.lean`, `Compact.lean` and `Moving.lean`; their mathematical explanation below is not represented as an independent non-author review of those three files. The parent reviewer must independently assess those files and their eventual elaborated declarations. The SHA256 inventory binds every inspected source byte; a changed file needs a corresponding review update.

## Original obligation and unchanged dependencies

The action is `continuation-maps--breaking-finite-energy`. It fixes the original coherent correction family C, its original positive weight, common constants and threshold, each original allowed breaking and each original neck beyond that threshold. Its target is integrability of the original `continuationDensity K` of the literal restored map of the already chosen correction zero. Its exact dependencies are:

1. `continuation-maps--breaking-coherent-corrections`.
2. `continuation-maps--breaking-smooth-recovery`.
3. `continuation-maps--breaking-physical-equation`.

The contribution does not construct C, its sliced inverses or its zeros. Those remain the first predecessor. It does not derive the preceding smoothness or equation in this action. They are used about the same literal map, as the second and third predecessors require. No original statement, assumption, edge or selected witness has to change to apply the new theorem.

## The actual stronger statement

`PaperFiniteEnergy` quantifies over an arbitrary supplied `RetainedPaperFrames` value. It is not restricted to a newly selected family. For every original stored member, both breaking signs, every admitted original neck and every state in the original full region, closed-strip physical smoothness and the original pointwise equation imply integrability of the original continuation density. `paperFiniteEnergy` proves this property at the weight certified by `OriginalPacketCylindricalWeight`. `retainedPaperFiniteEnergy` specializes it to the existing named frame choice.

This universal regional statement directly covers the already chosen zeros of any original coherent C once the preceding smoothness and equation results are applied to those same zeros. Requiring no completed-section-zero premise makes the local energy implication stronger: finite energy follows from the actual physical equation and original weighted coordinate membership. It does not claim that every regional state solves the equation.

A separate newly invented record named C would add no mathematical content and could obscure the original upstream correction contract. A small independent typed consumer can instantiate the universal statement at an already supplied dependent family of states, but this should remain validation support and should not be a new action or a replacement for the existing C.

## Exhaustive original-family coverage

The definition and proof both inspect exactly the nine constructors of the original `PaperContinuation` carrier:

| Original constructor | Energy application |
| --- | --- |
| `ordinary` | Both signs, all original compact-family members and all ordinary stages. |
| `compactPhysical` | Both signs on the original physical endpoint data. |
| `compactFinal` | Both signs with the original final-frame data and boundary labels. |
| `ordinaryToIncoming` | Both signs with the original ordinary and incoming endpoints. |
| `incomingToOrdinary` | Both signs with the reverse original endpoint order. |
| `selectedCompact` | Both signs at the original selected endpoint parameters. |
| `ordinaryToSelectedIncoming` | Both signs at the original selected incoming parameter. |
| `selectedIncomingToOrdinary` | Both signs in the reverse original order. |
| `selectedMoving` | Both signs and arbitrary original `forward : Bool`, using the full moving target and original buffered window. |

Every branch applies the energy result to `T b` or `T c`, the same supplied retained member. The proof derives the endpoint-rate certificates from `paperRateSuppliers`, the original chord-limit completion from `paperLimitLevelsComplete`, and the exact boundary and coefficient collars from the same original family. The moving branch preserves the supplied direction and uses the existing moving collar theorems. No extra compactness, chord regularity, centre energy or normalization hypothesis survives the paper-facing statement.

## Why the analytic argument proves the target

`PreglueComponents` recovers the original continuation component's outer continuous paths as its actual full Hamiltonian chords through the existing limit-level theorem. It does not replace those paths by constants or choose new exterior maps. Original endpoint rate suppliers give positive end rates strictly larger than the same retained weight. The native autonomous component is treated as its original length-independent continuation map; both original full chords are retained.

`PreglueLp` uses the literal preglue exterior identities. On the negative side the autonomous piece is shifted by +R; on the positive side it is shifted by -R. These translations preserve the original open-strip measure. The middle window is compact for each fixed R. Consequently the actual preglue's longitudinal ambient derivative is L2, although the preglue generally has a nonzero residual on its splice. The final centre theorem derives this property from the actual original components and their end certificates, rather than assuming it.

`FramedEnergy` derives smoothness of the coordinate from physical smoothness through the actual fixed readout and original tube. It then uses the existing anchored longitudinal estimate: the positive-weight W1,4 coordinate controls its unweighted L2 value and longitudinal derivative; subtracting the centre in the smooth readout controls the physical correction relative to the preglue. The readout's feature derivative bound is a proved field consequence of the same original frame. No independently assumed smooth-core membership, small source-norm hypothesis or reduced tube radius enters.

Finally the exact original continuation equation identifies the original density with the tame quadratic longitudinal energy. The existing confined energy theorem bounds its absolute value by the squared ambient longitudinal derivative on the compact image of this particular compactified map. The target manifold itself need not be compact. The same full ambient embedding supplies a tubular normalization; this does not change the physical map, datum, frame or source. Therefore the original density is integrable on the original open strip.

The existing native-strip memberships of the two input components are legitimate input data of a breaking. Membership or finite energy of the desired corrected map is never supplied as a premise. The proof does not recenter the completed equation at an already known solution and does not erase the nonzero preglue residual.

## Manuscript correspondence and limits

The relevant manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, Section 3: the discussion beginning with transverse monotone Lagrangian Floer theory and continuing through ordinary continuation, Hamiltonian transport and fixed-index continuation energy. The manuscript's convention is u_s + J(u_t - X_H) = 0. `ContinuationCore.continuationTimeDerivative` and `continuationDensity` use precisely this Hamiltonian-corrected time derivative and the pairing with the original longitudinal derivative.

The new result supplies the finite-energy step for physical maps obtained by the weighted gluing construction used by that discussion. It does not alter the paper's end terms, curvature allowance, boundary structures, coefficients or Hamiltonian convention. In particular it establishes integrability for each original neck; it does not assert a uniform numerical energy bound, convergence of energies as the neck grows, smooth jet convergence, inverse construction, injectivity, collar coverage, a chain-map identity or a completed proof of Jain's conjecture. These are separate actions.

No mathematical mismatch requiring a manuscript correction was found within this scope. The original action remains Open until exact fresh compiler/audit checks, an independent review of authored files, and executable artifact acceptance pass. If subsequently accepted, its application to coherent corrections remains conditional on the three unchanged predecessor actions above.

## Source identity

All six implementation sources are committed in local source commit `4887eacd1391c59a4b2c3a1dd0751c7ba27a4489`. Its Git tree `51b0ba9aece19d1ccdc09b20ceaf0ae1e5888dc9` is identical to the tree of published source commit `a85dae74dca74188be2acc09288f8dc205b528cc`. The following SHA256 values bind the same reviewed source bytes.

| File | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueLp.lean` | `c9192fbadb7a4efa1bc42d433b6a4e851bba8c469601eac8b4cfcbe358538589` |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueComponents.lean` | `ddaf47bdc4c058bac26b15c406b035fe35d3eb950967baf7c664811613558774` |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/FramedEnergy.lean` | `676cb9f71852199d617182da93b8438c36fa77b63ecfea31d66803e3c3f52200` |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/Compact.lean` | `845d5bb6b35b0eff9f11d87451222a93483ca2976e49c0a95bdeb3da599e4ab4` |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/Moving.lean` | `b33efff4c0a7b7c68272ce538d4259abf84589abaf6821a2d46af083e4bd730f` |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/Paper.lean` | `695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean` | `3e6b137d1954fb301e3a1480b8c6a5383a56b214023326625dae8136c8314dbd` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean` | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` |
| `JainFirst/Floer/ContinuationCore.lean` | `c2294d791b65eaff5c7777537f5ffac9c66f037791c9866258ea1909648012a6` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` |
| `blueprint/milestones.json` | `a5d308abdced5779e468df1a83e0fa9bf18c9fd724f8b85ef1b95fd888aa5a5f` |
