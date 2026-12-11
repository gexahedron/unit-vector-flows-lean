# Independent review: fixed-footprint separation of actual graph leaves

Reviewed candidate: `JainFirst/Unconditional/ContinuationLevelClass/OriginalGraphLeafFootprintSeparation.lean`, blob `20f3e0df3c7e483143c15e0dcb6518e6dfe41579` (86 lines, two public theorems).

Disposition: the mathematical contract and its producer/consumer match pass source review. This receipt is not a Lean compiler pass. The candidate is separate from the current 28-root inventory.

## Exact geometric directions

The `BubbleChartPair` declaration was checked at `TreeFootprintBudget.lean`, blob `3e213c278243ea6d5f7d1ec2940db264f6755b2f`. Its childRight case is a smaller chart j attached to i, with a point in P.attachment i; childLeft is the reverse direction.

The candidate invokes `NativeForestNearestRows.exists_direct_child_at_represented_puncture` with parent i and chart j in the first nested case, and parent j and chart i in the second. These are precisely the orientations of the retained source limits. Each conclusion contradicts the corresponding actual graph-leaf predicate. The distant case is returned without changing its centers, signed scales, clock, or limit.

The nearest-row consumer was checked against `NativeForestNearestRows.lean`, blob `559c8167febbe7e7098a20576b9ba539b8c72e41`. It uses both the no-ancestor row and the immediate-ancestor row of the same matched forest. The candidate does not assume minimality of an arbitrary marked forest, reselect a forest, or infer a direct child from the forward attachment implication alone.

## Finite quantifiers and footprints

For each supplied family A : Fin N → Set ℂ, boundedness is required for every A i. A does not depend on n. Two applications of finite `eventually_all` combine the finitely many ordered pairs into one tail of the original clock.

Leafness and distinctness remain implications inside that single eventual statement. Non-leaf pairs and equal-index pairs are handled vacuously; no separate classification or selection of the leaf set is needed.

For the remaining pairs, `affineFootprint_disjoint_distant_eventually` in `FootprintSeparation.lean`, blob `b5f28644d1f62b4ea057abcfcff874f8c6d8b059`, applies to the actual signed scales and the fixed bounded tests. `physicalBubbleFootprint_disjoint` in `FootprintBudget.lean`, blob `bb2696f675007f718341071435637dd94ed0ce21`, transports exactly that disjointness through the injective real-coordinate equivalence. The physical result does not assume new geometric separation.

There is no assertion of a tail uniform over all families A, no assertion for radii growing with n, and no new subsequence. For each fixed auxiliary accuracy/radius index the theorem can supply a finite eventual certificate to the existing strict diagonal; that later combination is not claimed by this candidate.

## Scope

This proves one real finite-surgery prerequisite: distinct actual graph leaves have simultaneously disjoint fixed bounded native footprints. It does not construct local-support cutoffs, perform a simultaneous surgery, restore a represented parent-junction neighborhood, or close the level-class-conservation action. No PDE or maximality theorem is applied to patched maps.
