# Independent original-contract source review

Action: `continuation-homotopies--end-breaking-preglue`. Claim: #234.
Reviewer: coordination_review, distinct from the authors of Generic and Main.
Review date: 10 December 2026.
Baseline checkout: `12c328d9fde7d002071c04dbacc8672493899ad8`.

## Result

**PASS at source level, pending actual strict compilation and emitted audit/evidence review.**

The two implementation files prove the whole recorded physical preglue construction for every supplied original matched native pair at every nonnegative fixed homotopy neck. This includes the narrower positive-neck, index-minus-one/index-one configurations specified by the original action. No desired preglue, smoothness certificate, boundary conclusion, replacement datum, or replacement representative is assumed by the final theorem.

This source review does not grant compiler acceptance or change any action status. The workspace became unavailable before any owned-root compiler result.

## Exact source fingerprints

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/HomotopyEndBreakingPreglue/Generic.lean` | `3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488` |
| `JainFirst/Unconditional/HomotopyEndBreakingPreglue/Main.lean` | `7fc3603fcca49067d630dffaca253cbf3baeafa97f32a0f13370b7175e01a356` |

Both files were read in full independently. The reused original preglue contracts, formulas and coordinate suppliers were checked in ContinuationBreakingPreglue/Main.lean, ClassesMoving.lean, EndCoordinates.lean and Paper.lean. The actual homotopy coefficient and track suppliers were checked in NativeRelativeContinuationMovingRelative.lean and NativeRelativeContinuationMovingTracks.lean. The manuscript correspondence was checked against paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex.

## Same physical data and all original configurations

Main.paperHomotopyEndBreakingPreglues uses the literal retainedData hQ W p s b, its original complete Hamiltonian-chord carriers, the given comparison families Kplus and Kminus, their original parameters bplus and bminus, the given relative parameter c, and the original fixed neck T. It does not choose any of those objects again. Its quantifier edge ∉ s covers every proper stage, including the empty stage. The unrestricted Boolean forward covers both round-trip directions. The original upper support is unchanged.

Both homotopy tails return to the same starting graph. The negative and positive tail lemmas prove that identity on the full compactified boundary, including the relevant endpoint. They use the actual two-cutoff clock, without identifying it with one fixed comparison track throughout the strip. The coefficient clauses are restrictions of translatedData_exact_tails on Iic (-T) ∪ Ici (T+1).

The common chord-flow coordinates are constructed by movingCollarCoordinates from the same retained end certificate and the original zero-Hamiltonian cylindrical datum. The definition receives no independent chart-existence premise. Coordinates are chosen once per common chord and do not depend on either component map, T, or the gluing length R. The original Kplus negative-collar identity identifies the chosen starting support; the positive homotopy tail uses that same support. No independently chosen coordinate systems are asserted equal.

## Literal splice and threshold

Generic proves the existing NegativeBreakingPreglueAt and PositiveBreakingPreglueAt certificates for the already defined negativeBreakingPreglue and positiveBreakingPreglue. No competing preglue formula is introduced.

At the negative end, w is retained at the central and input region, and the given autonomous u is evaluated at (s+R,t) on the outer tail; the splice is in [-R/2-1,-R/2+1]. At the positive end, w is retained at the central and output region, u is evaluated at (s-R,t), and the splice is in [R/2-1,R/2+1]. Thus R is the literal translation of the original autonomous representative. It is not replaced by a neck shifted by T, and w is never translated.

For T ≥ 0, R ≥ 2T+4 places both splice intervals in the actual respective autonomous tails and also gives R ≥ 4, as required by the original certificate. The final threshold is the maximum of this explicit geometric bound and the threshold supplied by the existing eventually_spliceGood theorem. That latter threshold is derived from the actual smooth native component maps and their complete chord limits. It is not an assumed gluing conclusion. The threshold may depend on the fixed configuration, exactly as allowed by the action.

The original compactified preglue definitions use a continuity guard outside the admitted ray. The newly proved continuous_raw clauses establish that every admitted preglue is literally the raw formula; the fallback value is not being used to prove the construction.

## Full conclusions

The original AtLength certificates include the literal whole-closed-strip formula, closed-strip smoothness, one retained chart on the buffered neck, original full outer input and output chord paths, both original boundary tracks on the whole compactified square, central and far-tail equalities on both the physical strip and compactification, exact coefficients and tracks on the splice window, and the original equation off that window. In particular the construction does not label the preglue a solution on its splice. The final predicate quantifies over both negative and positive matched configurations and all sufficiently large R for each supplied configuration.

Regularity, Fredholm indices, nonstationarity, finiteness of the configuration set, the eventual phase normalization, and correction existence are not needed to construct a smooth physical splice. The stronger theorem for every matched native pair therefore covers the original index-restricted configuration without adding an index or phase hypothesis. It supplies no analytic inverse, quantitative error, correction, finite-energy, or gluing-coverage result; those remain their distinct downstream actions.

## Manuscript correspondence and ownership

The current manuscript §3.1 retains the two selected comparison parameters, the same relative parameter, and the round-trip clock η(s+T)-η(s-T), and derives the inverse-up-to-homotopy identity by breaking and gluing. The present construction implements the physical end-breaking preglue used in that step. No manuscript amendment is indicated by this source review.

Before claim #234, the exact action and semantic end-breaking preglue scope were absent from all 65 live open issues/pull requests, their searchable comments, and current coordination. The older record-decomposition note explicitly released the newly split end-breaking actions. No peer source is changed by this contribution.

## Remaining acceptance boundary

The reviewed files have not yet been accepted by an actual Lean run. Fresh owned-root compilation, exhaustive actual-origin/recursive-axiom/type/body output, and independent verification of the resulting source-bound evidence remain required. This review must be supplemented or reissued if either mathematical source changes. The audit source is prepared by this reviewer and therefore requires a distinct audit-design reviewer.
