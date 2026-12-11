# PR216 original mathematical contract subcheck

Verdict: the native theorems prove the requested phase-normalization implication, conditional on the original selected reference-phase fields and the original strip-level readings. They do not prove the geometric suppliers of those fields/readings. No new mathematical blocker was found in the original implication. The coordinator must project its live prerequisite arrows onto the current pruned blueprint rather than copying the old proposal.

This review read the source at PR head `0a7e7698bcaefb4cacda78dd50e2c5aff3d954d1`, the corresponding original provider `AuditScan.log` in `/private/tmp/jain-merge-goal-20261211/pr216-original.zip`, and the retained original reference-phase definitions in current main. It did not rerun Lean or establish a new compiler qualification. The original transcript SHA256 is `16c5f34ffcff157e0737b4f3f223be6e7a3bf09e65d4dc08716801af38186b7b`; it contains 32 public type records and five expanded contract bodies. Its public native conclusions are at raw lines 36 and 37. Source snapshots and the extracted exact type/body records are saved alongside this report.

## Exact remaining premises

For the same supplied `SpatialStripTube S` at the retained weight `δ`, fixed smooth compactly supported cutoff `β` with support in the open strip, covector `ℓ`, fixed augmented inverse chart `C`, original offset `a₀`, and original autonomous strip `u`, the native theorem requires:

1. `C.source = openStrip × ball 0 S.radius` and `C(p) = (p.1, S.tube p)`.
2. On the support of the same cutoff, `S.tube(z-(a₀,0),0) = stripMap u.map z`.
3. The actual normalized integral `∫ β(z) ℓ(S.frame 0 (z-(a₀,0)) (mfderiv (stripMap u.map) z (1,0))) = 1`.
4. A sequence of actual `ContinuationStrip D lower upper continuationInput continuationOutput`, the supplied end centres `a`, their divergence to the appropriate signed infinity, and the original `SmoothReading ... a u.map`.
5. The supplied original central `SmoothReading ... 0 central` when using the two native wrappers. That hypothesis is returned literally.

All geometric arguments are explicit and refer to the same `S, β, ℓ, C, a₀, u`; the theorem does not select substitute data. The relation between these fields and the selected allowed breaking `b` is supplied by the upstream construction/selection. Native statements are universal in `D`, boundary tracks and complete endpoints and do not replace their carrier. They are stronger than an index-one-only analytic lemma, since no index-one premise is needed after the original readings are given.

## What is proved from those premises

- `Domain.referenceDomain` (source line 45; compiled body raw line 19) is exactly the original inverse-chart target condition on the fixed cutoff support. `referencePhase` (line 50; compiled body raw line 21) integrates the same inverse fibre coordinate against the same cutoff/covector over support and volume restricted to the open strip. Substituting `β = reference.test.cutoff`, `ℓ = reference.test.covector`, `C = reference.chart` and the same offset gives `OriginalReferencePhase.domain/phase` at identity alignment by expansion. `ReferencePhase.lean` supplies the exact source/graph, centre-on-support, cutoff and normalization fields.
- `reference_phase_centre` (ReferenceIntegral line 48) derives domain membership and zero phase at `u` from the exact chart and centre fields. `reference_phase_hasDerivAt` (line 84; raw public line 32) derives derivative **one** under positive physical translation from the normalized integral. No derivative-one or pre-existing return is an additional native premise.
- `exists_small_signed_radius` (SequenceRoots line 32) derives signs from derivative one at the limiting map. `exists_roots_tendsto_zero_of_local_continuity` (line 59; raw public line 16) uses those signs, continuity and the intermediate value theorem to choose roots tending to zero on the **entire supplied sequence**. It takes no subsequence and needs no derivative at nearby source maps. It minimizes absolute value on one fixed compact interval; uniqueness and a continuous selector on all nearby maps are not claimed.
- `exists_small_returns_of_normalized_phase` (PhaseReturn line 28) applies that result to the original phase on its own open domain. `Native.exists_reference_small_returns` (line 51) derives every required phase/return property from the raw reference fields.
- `Native.native_negative_phase_normalization` (line 146; raw public line 36) and its positive counterpart (line 180; raw public line 37) give `R : ℕ → ℝ`, `R → +∞`, `R_n-|a_n| → 0`, and **eventually** `R_n > 0`, original-domain membership, and exact original phase zero. The negative readback is literally `v_n(s-R_n,t)` and the positive readback literally `v_n(s+R_n,t)`, because `physicalTranslate q m(z)=m(z-(q,0))` (Core line 34).
- The same autonomous physical limit is retained. The source continuation sequence is unchanged, and the original central smooth reading at centre zero is returned as the same hypothesis. Only the end reading centre is adjusted by a quantity tending to zero.

## Scope and status consequences

The active phase-normalization node should remain **Conditional** until its live original geometric suppliers are proved. The proved implication must state that phase zero/domain membership holds for all sufficiently large `n`; local phase data and convergence do not constrain an arbitrary finite prefix. It must keep the original selected witnesses and full sequence, with no change in representative or central map.

`HasContinuousPhaseReturn` and the older Core wrappers remain auxiliary results only. The final native route bypasses that predicate and proves sequential small returns from the actual original phase fields. It is incorrect to list `HasContinuousPhaseReturn`, assumed phase roots, or an assumed normalized phase derivative as open conditions of the accepted native result.

There is **no weighted-coordinate/tube closeness premise or conclusion** in the accepted native normalization theorem. Compact-window values are converted to compact-open physical convergence by `physicalProfile_tendsto_of_compact_windows` (Domain line 132); the original end `SmoothReading` is used only through its values. Smooth jets at the adjusted end centres, a unique/continuous return selector on an entire neighborhood, nonlinear weighted closeness, gluing coverage/collars, compactification and finite counts are outside this action. Their absence is not a gap in its stated phase-zero conclusion, and they must not be added as proved consequences.

No build, publication, canonical edit, Git mutation or external service action was performed.
