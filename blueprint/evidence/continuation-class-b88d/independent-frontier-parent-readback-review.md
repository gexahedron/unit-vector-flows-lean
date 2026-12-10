# Independent original-frontier parent-readback review

Source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalFrontierParentReadback.lean`.
Exact reviewed blob: `8c06930c7008c54765d0441697584b3f7529b93a`.
Result: the source-level mathematical contract passes. Compilation is pending.

## Exact scope

The two public heads are `original_parent_compact_reads_after_frontier_changes` and `original_parent_values_away_after_frontier_changes`, in namespace `JainFirst.Unconditional.ContinuationLevelClass`.

The exterior estimate is imposed only outside every current frontier support. This is the correct condition for a postorder complement that also differs from the original map on incomparable frontier cuts. It does not silently replace that condition by exterior control outside direct children alone.

The original moving lower/upper tracks, packing P, forest T, supplied strict clock σ, center/scale functions, original maps and attachment sets remain unchanged. The complement w is only continuous. Neither a differential equation nor maximality is imposed on w.

## Private distant-support estimate

I checked the reciprocal-separation argument in full. Write m=max(|r|,|s|) and d=dist(c,a). Actual chart separation gives m/d→0. The supplied weighted-width limit yields |R|m/d→0 by taking absolute values. A fixed bounded test has norm at most a positive B, so the sum Bm/d+|R|m/d eventually lies below 1. Eventual parent-scale nonvanishing gives m>0; separation then gives d>0. Multiplication by d is justified.

The signed affine displacement satisfies dist(c,c+r z)=|r|‖z‖≤Bm. The proposed support radius R|s| is at most |R|m, even if R is not nonnegative. The triangle inequality therefore gives the required strict exclusion from every such support. No unproved rate of ordinary distant-chart separation is used: the stronger weighted-width limit is explicit.

I checked the actual `Bornology.IsBounded.exists_pos_norm_le` declaration in pinned mathlib and the signed `planeRescale` norm identity. No compactness or target-image premise enters this geometric estimate.

## Actual compact tests

For a frontier direct child, the source uses its actual original parent coordinate and the accepted compact-test/child-patch separation helper. For a path-incomparable frontier node, it invokes the reviewed original-nearest-row theorem from `OriginalForestAntichainFootprintSeparation.lean`, blob `9210f03b08baa0ae31e3a31013da58ff6da29c42`, then applies the private weighted distant estimate. Both chart orientations are handled by explicit distance/max commutation.

Finite `Fin N` quantification combines these exclusions on one tail. The physical parent test is eventually inside the original strip by P.native_test. The unchanged native readback converges uniformly on the fixed compact test. The global exterior error and the native error then give the claimed complement convergence by the target metric triangle inequality.

The accepted comparison source `ActualParentReadbackAfterApproximatePatches.lean`, blob `aa3b09d49932e62ce0512687f7dd80d1e4a9f973`, was read for the exact native readback definition, compact-test separation call, and triangle orientation.

## Locally uniform conclusion

The second theorem chooses a small closed relative ball in the original closed native domain, avoiding the finite attachment set. It applies the compact theorem and the metric locally uniform criterion. Boundary-domain points are retained by the relative neighborhood construction. It proves convergence off the unchanged original attachment set only; attachment restoration remains a separate theorem.

## Remaining producer obligations

The actual frontier must satisfy the stated direct-child-or-path-incomparable classification, and the common slow schedule must supply the direct-child and weighted distant-width limits. These are geometric scheduling obligations rather than an assumed convergence conclusion. This module does not claim to construct that schedule or the frontier.

The radius R must bound the actual physical cut support. For signed boundary rectangles, the separately reviewed factor-2 support bound must be incorporated when the assembly chooses R; no such factor is silently inferred here.

There is no source-level objection and no requested change. This receipt is independent source review, not executable acceptance, and it does not expand either frozen build inventory.
