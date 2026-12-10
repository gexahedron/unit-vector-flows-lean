# Independent review: same-forest nearest-row refinement

## Exact source and scope

Reviewed the complete `JainFirst/Unconditional/ContinuationLevelClass/OriginalForestNearestRefinement.lean`, blob `386a062b29e2d20e9bc78718b1cc9c7fd28da581` (103 lines, two public theorem heads).

This is a mathematical/source-contract review of an isolated candidate. Compilation and public-origin/axiom evidence remain pending. No production module or current 28-root inventory is changed.

## Exact retained forest

`NativeForestNearestRows.exists_original_refinement` constructs the forest on P.refineOriginal τ hτ by copying the literal root function, dependent bubble payload function, domain/curve readback, parent function, parent matching and root matching. Its only coordinate changes are composition of the existing parent center and scale limits with the same strict τ.

The output retains:
- F′.root = F.root;
- HEq F′.bubble F.bubble;
- F′.parent = F.parent;
- NativeForestNearestRows F′.

The heterogeneous equality is appropriate because the bubble type is indexed by the root function. In the actual construction both functions are definitionally copied, so HEq.rfl is exact. No replacement payload, root datum, attachment coordinate or parent edge is selected.

I checked the defining MatchedNativeBubbleForest fields. P.refineOriginal leaves the domain, map and finite attachment sets unchanged, so their copied readbacks and matching equalities have the correct types.

## Nearest rows and original-clock recovery

For a parentless node, any alleged ancestor on the refined clock is pulled back by `nativeAffineParent_refineOriginal_iff` before applying the original no_ancestor row. This is the essential converse step: no subsequence-only center limit is silently promoted to an original-clock ancestor.

For a recorded parent, `immediateNativeAncestor_refineOriginal_iff` transfers the original immediate-parent certificate to the refined packing. Both existing equivalences use the actual original chart-pair classification and nonzero scales.

I read their defining source `CompactBubbleOrderedGhostInteriorRefine.lean`, including both directions. The iff orientations in the candidate are correct: .1 recovers an original ancestor from a refined one; .2 transports an original nearest ancestor to the refined packing.

## Actual readback wrapper

`OriginalRescaledMatchedBubbleTrees.exists_original_nearest_refinement` consumes the actual T and uses that same forest output. Every T.maps readback is refined by the same strict τ. The every_root witnesses are preserved through the exact parent/root function equalities. The NativePhysicalAffineMapReadback type depends on P's centers, scales, map and domain, so it remains valid independently of choosing the forest proof fields.

The boundary-label functions remain arbitrary functions of ChordInterval. No fixed-pair specialization or analytic assumption was introduced. The new theorem therefore supports freezing an all-child nearest choice on an original subsequence while retaining the same graph/payload data for later packet construction.

No mathematical issue was found. This is a geometric/readback preservation result, not a local image estimate, a minimal-exception assertion or whole-forest class conservation.
