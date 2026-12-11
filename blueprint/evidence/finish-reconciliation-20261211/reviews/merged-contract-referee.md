# Independent merged-contract review

Reviewed checkout: `/Users/n.ulyanov/.codex/worktrees/finish-blueprint-reconciliation-20261211/jain1`.
Comparison base: `dbff243b1`.
Reviewed final mathematical state: 688 active nodes, 609 `proved`, 76 `open`, 3 `conditional`.

## Verdict

PASS for the requested reconciliation of proof contracts, with the remaining constructions explicitly Open. This is a source/statement/dependency review, not new Lean acceptance and not a proof of Jain's conjecture or of either disc hypothesis.

I independently read AGENTS.md, the changed milestone statements and their dependency lists, the relevant current Lean contracts, and the changed paper passages. I wrote my own JSON/base-comparison and reachability checks. I did not use the author's verification scripts or the other review reports as independent evidence and did not compile Lean.

## Four-retraction graph route

PASS. `JainFirst/Pairwise/EdgeReplacement.lean` defines `ChainRetract d d'` with its homotopy based on the domain of `d`, and proves acyclicity of `d` from acyclicity of `d'`. `JainFirst/Pairwise/RetractedEdgeComparison.lean` uses exactly:

- `ChainRetract dU s` for the incoming sphere;
- `ChainRetract dO s` for the outgoing sphere;
- `ChainRetract (triangular dU a dW) dO` (or its other ordering) for the moving cylinder;
- `ChainRetract t dW` for the torus.

The theorem `RetractedEdgeComparison.torus_acyclic` composes those four directions and the cross-block identity. It does not need operator square-zero premises or strict equality of independent end operators. `RetractedFiniteStageCountEndpoint.lean` retains the ordinary-stage counts and obtains stage nonacyclicity by the contrapositive of this exact implication. Its final theorem is conditional on `RetractedGenericFiniteCountWitnessConstruction`, as the revised `final-route` milestone says.

The paper's three compact based identities are based at the actual incoming sphere, actual outgoing sphere, and original ordinary torus. Its moving identity is based at the actual triangular complex. This matches the Lean directions. The three unused opposite compact based identities and the strict `joint--edge-comparison` producer are unnecessary for this route.

## Compact relative scope, atomicity, and fixed-K reuse

PASS. The new compact branch concerns the three retained *relative round trips* H(tau,c), not new fixed-K copies. It distinguishes local native-zero charts, universal onto-ness at positive neck, identity-face regularity, relative parameter selection, actual index attachment, energy, extraction, classes, index loss, energy convergence, finite counts, composition/end-breaking gluing estimates, coverage, topology, chain maps, and based identities. These are individual mathematical conclusions or same-witness constructions rather than a single record-construction node hiding unrelated obligations.

`NativeRelativeContinuationCompactRelative.lean` supplies the exact selected compact relative data, its identity at zero, unchanged full ends, fixed selected forward/reverse windows, and middle-limit behavior. It does not supply the new native local-homeomorphism, regularity, compactification, or counted-identity conclusions. `RelativeContinuationFredholm/CompactSelected.lean` retains one compact section/Fredholm packet and its actual state-plus-neck index increment. `RelativeHomotopyChartCover/Selected.lean` still takes `LocalChartsAtPositiveSolutions` as a premise of the compact countable cover. Keeping these missing applications Open is correct.

The existing fixed-K pipeline already ranges over the required compact and moving problems. In particular `NativeSelectedContinuationRegularityPaper.lean` defines nine `PaperContinuation` constructors, including `selectedCompact`, ordinary/incoming constructors, and `selectedMoving`. The existing breaking-preglue statement explicitly ranges over every such problem and member. Reusing these fixed-K actions for the six directed compact maps is justified at the blueprint-contract level; adding a second parallel fixed-K analytic branch would duplicate that scope.

The new compact chain-map identity is scoped to the six compact directed comparisons. The old `cylindrical-comparison--comparison-chain-maps` is explicitly scoped to the two moving comparisons, so these two conclusions do not duplicate each other. Only three compact based round trips are active.

Both compact nonlinear-remainder statements now explicitly put their closed source balls in the actual coordinate region. This is needed for Newton's theorem and was missing in the first reviewed draft. Later class/coverage/topology statements keep the same preglues, frame families, phase, relative parameter and corrections. No narrower moving theorem is silently used as a proved compact theorem.

## Outgoing Hamiltonian transport

PASS after removal of two unnecessary Open exact-application nodes. `HamiltonianImageStripCarriers.lean` constructs actual forward/inverse strip homeomorphisms, translation-quotient and isolated-carrier homeomorphisms, and energy/full-end transport for the canonical final frame of the *same* original datum. `HamiltonianImageNativeCounts.lean` proves the endpoint gauge formula (`chordFinalFrameModuli_evaluation`), finite native count formula (`chordFinalFrameIsolatedCount_eq`), and actual matrix conjugacy (`chordFinalFrameCountMatrix_eq`). These are sufficient exact applications when the outgoing ordinary datum, lower brane, background-brane decorations and character are chosen as those canonical transports.

With original chord labels, the source formula is d0=A s A^-1, where A=diag(chi(-g_x)); hence J=A satisfies d0 J=J s. In the outgoing compact retract i=J^-1 R0 and p=I0 J, so p i=I0 R0 and the already-required based homotopy remains the one on the actual outgoing complex. The revised paper states this correctly and includes the chord relabelling in J.

These same-datum formulas do not identify an independently selected actual outgoing cylindrical boundary pair or its installed endpoint/branes/caps/character readbacks. `cylindrical-comparison--identify-end-complexes` remains Open for the physical boundary equality, and `compact-comparisons--autonomous-weights` remains Open for the actual installed compact endpoint weights. This separation is honest. The paper now uses phi1 composed with phi_t^-1, agreeing with the canonical flow from t to 1.

## Disc inverse growth and quantitative coverage

PASS as a sufficient conditional replacement, not as a solved inverse problem. The previous request for a scale-uniform inverse has been weakened explicitly to an actual same-slice inverse with one finite-carrier upper bound M(epsilon)>=1 satisfying M(epsilon)^2 sqrt(epsilon)->0. The normalization is now its own Open producer. The old uniform contract is preserved exactly in the archived before-actions record.

The actual source contracts support the estimates used in the paper. `RetainedJointOriginalDiscWMeasuredCentreProfile.lean` defines the common error envelope C exp(delta(|node|+1/4)) sqrt(epsilon) and bounds the original local-S measured centre residual by it. A fixed finite node assignment therefore gives A sqrt(epsilon). `RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean` provides one actual original source ball lying in the region and its quadratic Lipschitz remainder bound. `RetainedJointOriginalDiscWMeasuredRemainder.lean` provides the actual value-dependent estimate on the regional domain, without requiring the weighted source norm to be small.

For r=2 A M sqrt(epsilon), the Newton-map Lipschitz constant is at most 2 L M r=4 L A M^2 sqrt(epsilon), and its residual contribution is at most r/2. Thus D1 gives a self-map contraction on the shrinking closed slice ball and corrections tending to zero. This proves neither a scale-uniform inverse nor uniqueness on a fixed positive source ball. The paper says so.

For the approaching regional sliced zero y supplied with the same normalization, the value-form estimate at y and zero gives ||N(y)|| <= 2 K ||V y|| ||y||. D2 makes 2 K M ||V y||<1/2, so inversion on the same slice and absorption give ||y|| <=2 M ||F(0)|| <=r. Closed-ball uniqueness then identifies y with the previously chosen correction at the same retained scale. Since those scales tend to zero, this yields the every-small-scale tail representation required by disc coverage. The new quantitative-entry action is therefore necessary and genuinely independent of mere qualitative ||V y||->0 when M may grow.

No local-S obstruction is claimed from an ordinary-face no-uniform-inverse result. No norm replacement, weighted-translation isometry, uniform equivalence down to scale zero, or new inverse upper bound is asserted. Positive-scale inverse/correction continuity is a local block-inverse deduction; it gives no scale-zero bound. D1 and D2 remain unproved.

## Status, dependency, and preservation checks

My direct JSON/base checks found:

- 688 entries and 688 unique active IDs: 609 proved, 76 Open, 3 Conditional;
- no status-value changes for any retained node relative to dbff243b1;
- every new action Open;
- no missing dependency IDs, no cycles, and every active node reachable from `target`;
- `target` still Open, and the changed proved endpoint statements are conditional algebraic implications matching existing Lean source contracts;
- exact base-record preservation in before-actions.json for the strict joint action, former endpoint omnibus, and former uniform disc inverse.

The first draft had 690 nodes; removing the two canonical same-datum applications accounts for the final decrease to 688 and Open decrease from 78 to 76. No proved-count increase or hidden status promotion occurs.

The paper now labels its main graph implication conditional and explicitly states that D1/D2 and the retained geometric constructions remain required. It does not present the source/metadata reconciliation as an unconditional mathematical proof. I found no remaining blocking contract error in the reviewed changes.
