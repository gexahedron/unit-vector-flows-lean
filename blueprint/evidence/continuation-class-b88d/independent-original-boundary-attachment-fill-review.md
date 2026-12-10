# Independent review: actual boundary filling through unrepresented attachments

Reviewed source: `e54f026c613045bc737bbb2278c0a848d2b079a1`, 591 lines. This source implements the public declarations:

- `ContinuationBubbles.frozen_actual_boundary_whole_neighborhood_of_no_old_descendant`
- `ContinuationBubbles.frozen_actual_boundary_values_away_from_represented_sites`

The mathematical source-contract review passes. This is not compiler evidence; the candidate and source19 dependency remain subject to the standard build and axiom guards.

## Exact match to source19

The common explicit binder block, from hf through the original energy bound hB, was compared as a literal string against `frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant` in source19 blob `5498ed5d0908e712ab29b15cc238d4b97414f59f`. The 2,736-character blocks are identical.

The boundary consumer adds the actual stored branch witness top / hEdge and membership of the site in the actual native domain. Its no-descendant premise is the same original-clock statement: there is no distinct old chart whose centre difference divided by the signed parent scale tends to this site and whose signed scale ratio tends to zero.

It does not add a no-atom, small-image, whole-mark, residual-fence, boundary-regularity, or class-conservation premise. It derives the required mass estimate by invoking source19.

The original graph datum, G, source and target embeddings, readback, original trace, terminal disc closure, compact confinement and energy bound are retained. The trace is required only on `complexStrip intersect L-preimage(ball q 1)`, exactly as source19. The private physical half-disc adapter asks for trace on the corresponding open ball q 1, not on its closed ball.

## Signed source and original-clock identities

The actual shape first supplies P.domain parent = HP. The root anchor and the eventual literal edge imply that the retained root coordinate is on that same edge.

For the lower branch, d is the original positive parent scale. For the upper branch, d is its negative, hence positive eventually, and the existing upper source chart reverses both real coordinates. The proof does not substitute a different positive-scale map. It proves the exact eventual identity, for every native y,

    LInv (boundarySourceAffine top q (planeRescale c_n d_n y)) + shift_n
      = planeRescale (P.center parent n) (P.scale parent n) y.

It then proves equality of the evaluated original maps at every y, on the same eventual original clock. This is used both to obtain pointwise good-set readback and to return the final whole-neighborhood conclusion to the literal original affine map.

The identity d_n^2 = (P.scale parent n)^2 is proved for every n. Together with the coordinate identity it transfers source19's original density exactly. The density is integrated over the complete HP intersect closedBall site r, including the exceptional site and any represented points that happen to lie in that ball. No deleted-point integral is substituted.

## Whole-neighborhood analytic estimate

The private analytic core uses the supplied selected graph's tame neighborhood and the genuine original continuation equation. The product graph label has precisely the actual chosen lower or upper trace, derived from hFirst and the original hTrace.

For a fixed mass radius r, the positive affine half-plane map sends the full relative closed ball exactly onto a full relative closed ball of radius d_n*r. This is the existing `positive_signed_affine_relative_half_balls` theorem. Compact collapse places that entire set in the unit signed source chart and the open physical root window eventually. This is a forward source-containment proof; it does not infer a forward fence from a one-directional inverse fence.

The graph-area input is bounded by the same native mass plus literal geometric source area. The source area equals d_n^2 times the fixed relative-ball area and tends to zero. The actual density comparison holds almost everywhere by the interior native equation; the removed real line has zero area. The image conclusion still includes the real boundary because the existing signed half-disc theorem uses the actual smooth boundary trace.

A single fixed y outside the finite old exception set is chosen inside the smaller relative half-ball. Completed-payload continuity brings its limiting graph value close to the desired filled value, and original good-set pointwise readback gives the required graph anchor at y. This step does not assume convergence at the exceptional site.

The ambient W in source19 is only a finite-dimensional normed space. The candidate correctly composes the original embedding with the existing continuous linear equivalence `toEuclidean` to satisfy the inner-product target requirement of the half-disc estimate. It does not declare an invented inner-product instance on W, change the original source19 inputs, or change any map or density.

All selections in this argument are fixed radii, points and neighborhoods. No new subsequence of the original packing is selected.

## Final locally uniform consumer

The second theorem removes precisely sites in the original finite attachment set which have a represented smaller old chart at that point. It makes no claim that these are already the direct children of an exported nearest-parent forest.

Its proof invokes the existing `original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform` with:

    S = original domain minus represented sites
    F = original finite attachment set.

Continuity comes from the actual completed payload on its whole domain. Away-from-F convergence is restricted from the same hActual.maps parent. At each site in S intersect F, exclusion from represented sites gives exactly the no-descendant premise needed above. The returned whole relative ball, intersected with S, is an actual neighborhood within S. Thus the original maps converge locally uniformly through all harmless extra exceptions on their unchanged clock.

This improves actual map convergence. It does not prove a total neck/junction PolygonClass identity, equate scalar area or Maslov data with an integral class, or close the full continuation level-class action.

## Delta from the earlier root-reviewed candidate

Both public theorem headers are byte-identical between `1d966ee6771b58cbb41dfd1e28412d5c2c90f0b3` and the reviewed `e54f026c613045bc737bbb2278c0a848d2b079a1`.

A literal comparison confirmed that the entire delta consists of:

1. Replacing the private compact-collapse proof by the existing signed `eventually_footprint_subset_ball`.
2. Replacing the private completed-payload confinement proof by `original_root_ray_confined.1`.
3. Adding the import which exposes that existing confinement helper.

There is no other source change in that revision.

## Inspected dependency bindings

| Source | Git blob |
|---|---|
| OriginalNoAtomSmallMass.lean | 5498ed5d0908e712ab29b15cc238d4b97414f59f |
| OriginalNativeSignedHalfDiscWholeMark.lean | 29934a1befb3649716806f1001ccc015fc5ccfc7 |
| OriginalRelativeHalfBallsAffine.lean | 40db8f26d4b474c4d2ac2cc730117103c1dc1327 |
| OriginalWholeMarkConvergence.lean | f13454b619414efa254301de70dd3a593c0a773c |
| BoundaryNeckComparableNativeAffineReadback.lean | 6c490398e1e33450ce9effb065f86f7a35601f37 |
| PhysicalForestCylindricalOriginalRootChildRays.lean | dda8e401c83bd8908650c7186bee3356d71d33dc |
| BoundaryMovingAffine.lean | fdbccbf93b8c7514bde6f3f27b68bd6eb0861667 |
| StripBubble2Separation.lean | efb7ff963b980266a6d1325eaf5d2a88310c17d9 |
| Mathlib/Analysis/InnerProductSpace/EuclideanDist.lean | f00f54b5654b147db92172309592badad0de4664 |

No source, branch reference or active verification inventory was changed during this independent review.
