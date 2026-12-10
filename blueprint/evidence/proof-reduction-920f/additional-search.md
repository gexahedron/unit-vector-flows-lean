# Final extra search: no additional certified retirement

This is a new, read-only follow-up to `/tmp/920f-independent-math-review.md`. It does not amend that review or its nine accepted retirements. The reference integration baseline is main `c20e46f64a5e43459fbe78bf68847610b2a07e14`; the parent is integrating concurrently. I have not edited the graph, Lean source, or manuscript, and I have not performed a new Lean build.

## Verdict

I found no further action that can presently be retired by an exact application of an accepted declaration to the unchanged selected objects. The strongest additional opportunity is the H end-breaking preglue: the existing low-level splice is already sufficient for its mathematics, but its final continuation wrapper normalizes the autonomous tails to cutoffs 0 and 1, whereas the retained H has cutoffs `-tau0` and `tau0 + 1`. An explicit general-cutoff wrapper is a small, well-defined follow-up; it has not been silently credited as existing formalization.

The other apparent count/continuity collapses still need actual native count or physical readout attachment. Existing generic algebra does not erase those constructions.

## 1. H end-breaking preglue: a precise near miss

### Existing sources

- `JainFirst/Unconditional/ContinuationBreakingPreglue/ClassesMoving.lean`: `breakingPreglues`, lines 73ff, is generic in the continuation datum, two boundary tracks, endpoint data and full chord paths. It has no index, regularity, or nonstationarity premise.
- `JainFirst/Unconditional/ContinuationBreakingPreglue/Coordinates.lean`: `NegativeExactCollar` and `PositiveExactCollar`, lines 169 and 177, require exact coefficients on `Iic 0` and `Ici 1`, respectively, and the same normalized boundary collars.
- `JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean`: `negativeBreakingPreglue`, `positiveBreakingPreglue`, `exists_negativeBreakingPreglueAt` and `exists_positiveBreakingPreglueAt` keep the literal central continuation component and translate only the autonomous component. Their formulas already use the correct physical neck R.
- `JainFirst/Unconditional/ContinuationBreakingPreglue/Splice.lean`: `ChordFlowCoordinates.eventually_spliceGood`, lines 216ff, proves smoothness for **every offset c**, and supplies the buffered chart-membership estimates. The formulas and their left/right equalities are in the same file. Thus there is no missing general smooth chart splice.
- `JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean`: `translatedData_exact_tails`, lines 112ff, gives the SAME H datum exactly equal to A on `Iic (-tau0) ∪ Ici (tau0 + 1)`.
- `JainFirst/Pairwise/NativeRelativeContinuationMovingClock.lean`: `clock_negative_tail` and `clock_positive_tail` give the corresponding exact round-trip boundary clocks. `NativeRelativeContinuationMovingTracks.lean` gives the same end-profile and full end-face readbacks.

### Exact unchanged-map construction

Fix the original configuration e, tau0 > 0, central native solution w of H_tau0, the original autonomous representative v, and their full common chord x. Use the existing endpoint `ChordFlowCoordinates` for that same x and the same starting profile. The two round-trip ends have that same starting profile; no endpoint path or brane is replaced.

For negative breaking, define U_R to be the existing literal `negativeBreakingPreglue C w v R`. For positive breaking, use the existing positive formula. Obtain a threshold from `eventually_spliceGood` for these same two maps, and increase it to at least `2*tau0 + 6` (the additional margin also covers the buffered positive neck).

The negative splice window `[-R/2 - 1, -R/2 + 1]` then lies inside `(-infinity, -tau0]`. The positive splice window `[R/2 - 1, R/2 + 1]` lies inside `[tau0 + 1, infinity)`. The larger buffered window used for chart membership is also in the relevant tail after this increase. Therefore:

1. Smoothness is the already-proved generic splice result, with offset `R/2` or `-R/2`.
2. Outside the splice, the formula is literally w or the required translate of v, by `negativeFormula_left/right` or `positiveFormula_left/right`.
3. On the splice, H's boundary tracks are the same fixed endpoint branes. The existing flattened-plane interpolation lemma `chartPreglue_neck_mem` applies to both inputs, and flowing forward preserves the original boundary readback.
4. `continuous_compactifyStrip` and the literal outer formulas give continuity on the compactified square and exactly the original complete outer chords.
5. If the stronger existing `NegativeBreakingPreglueAtLength`/positive record is desired, the off-splice PDE follows from the native germ theorem, and the exact-window clauses follow by restriction of `translatedData_exact_tails`.
6. The retained finite end-breaking carrier permits taking one maximum threshold without changing any preglue or representative. Its finiteness is still supplied by the existing homotopy-count and autonomous-count producers.

This gives a full mathematical construction without translating H, w, or the physical neck coordinate. It also avoids introducing a new sigma-dependent frame, a new weight, or a new regular member.

### Why it is not counted now

The final existing `exists_negativeBreakingPreglueAt` and positive wrapper demand the stronger normalized collar records. H_tau0 does not satisfy those records for tau0 > 0. No existing arbitrary-cutoff wrapper or exact shifted-native readback was found. To turn the preceding proof into a source-level application, generalize the collar cutoff or add the H-specific wrapper using the low-level splice lemmas. That adapter must be completed and audited; it must not be hidden inside a claim that the all-nine `PaperContinuation` theorem already includes H. The nine constructors include selected moving K, not the relative round-trip H.

The residual estimate is a subsequent opportunity, but it additionally needs the SAME H preglue record, H's exact end-rate attachment at the retained weight, and the original physical weighted residual reader. The fixed-K `paperRateSuppliers`/`PaperContinuation` result alone is not that attachment.

## 2. Weighted boundary to the actual homotopy operator

`continuation-homotopies` has `continuation-homotopies--weighted-boundary` as its sole direct prerequisite. It is tempting to delete the former as a generic algebraic corollary. I did not certify that deletion.

The generic algebra is indeed already available:

- `JainFirst/PSSClassCounts.lean`: `classCount_sum`, `classCount_product`, `classCount_twoStage`, `classCount_eq_of_boundaryEven`, and `specialized_classCount_eq_of_boundaryEven` turn exact class-labelled finite boundary decompositions into the corresponding scalar equations.
- The same file defines `countMap` on finitely supported free modules and proves its exact matrix entries with `countMap_single_apply`.
- `JainFirst/PSSComparison.lean`: `comparison` constructs a homotopy equivalence from six explicitly supplied boundary identities.

But the retained action asks for the equation on the actual triangular total operator, using the chosen actual continuation maps. `nativeContinuationCount` in `Pairwise/NativeContinuationCountColumns.lean` is a fixed-label, single-generator-carrier matrix, with native input columns and output rows. It is not the native two-carrier moving comparison count. `VertexSelectedContinuationCount.lean` explicitly reverses native input/output for the paper's increasing-longitudinal order; that fact cannot be ignored when composing counts.

The current generic count map does not by itself identify the original selected moving i and p, the original index-minus-one H count h, the chosen common character, and the actual triangular source operator under one agreed row/column convention. The geometric weighted-boundary producer assembles the correct face contributions, but the reviewed source does not already contain this complete actual-operator attachment. Moving it into an implicit assumption of `BoundaryIdentities` would hide the remaining assembly. In addition, `PSS.comparison` takes `HomologicalComplex` inputs, which already include square-zero; importing that interface would impose a condition the current raw-operator route deliberately avoids.

The same obstruction applies to an attempted automatic retirement of `cylindrical-comparison--comparison-chain-maps` or `transverse-test-image--independent-weighted-map`. The generic finite-sum algebra should be reused when those exact native count/readback interfaces are implemented; no new general chain-homotopy algebra is needed.

## 3. H native continuity is not merely continuity of equation values

I also checked `continuation-homotopies--composition-native-continuity` and `continuation-homotopies--end-breaking-native-continuity` against the accepted fixed-K continuity machinery.

`ContinuationNativeContinuity/Core.lean` proves the genuinely generic `continuous_of_local_regional_coordinates`. `RetainedAdapter.lean` and `CoherentAdapter.lean` then apply it to the same fixed-K frame family using the supplied background certificate and the original coherent correction's source gauges. In particular, `continuous_nativeMap_of_coherentCorrections` consumes a certificate that supplies both correction continuity and `HasLocalGaugeNativeC1` for the SAME original frame family.

For H the actual family of native readout maps depends on the neck and, at an end breaking, also on sigma. The current H equation-continuity contract gives continuity of F after the source gauge; it is not itself a theorem giving continuity of the full physical readout into continuous maps of the compactified square. The same regional readout/background attachment is still necessary. The generic topological theorem identifies exactly what can be reused, but does not supply that attachment automatically. No deletion is credited.

## 4. Earlier rejected shortcuts remain rejected

The final search did not repair any of the earlier concrete mismatches:

- Recovered index one: coefficient-class additivity lives over the enlarged lower label, while the index/capped-class comparison uses the smaller graph label. No accepted inclusion/injectivity/lift bridge was located.
- Full fixed-index energy: the original compact-Q/full-chord class-to-area adapter remains; the cylindrical estimate does not cover every compact constructor.
- Full bubble-negative-index: retain the original compact image-Maslov, actual fixed-state index and state-plus-parameter Fredholm attachments.
- H end-breaking finite energy: the useful local-tail theorem applies to the canonical `relativeMovingTube`, while the existing arbitrary future end-breaking frame contract does not identify its tube with that gauge. Uniform bounds alone do not provide integrable tails.

The proper-ray and compact-path-arcs donor handoffs remain separate claimed work, not new reductions in this patch.
