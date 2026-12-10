# Independent source review: true original-root clearance fences

Scope: source review only; no compilation or executable acceptance is claimed.

Reviewed source: JainFirst/Unconditional/ContinuationLevelClass/OriginalMixedRootClearanceSources.lean
Git blob: 78c12fe7cc26c59b6552e09b2c86004a2c6c0623
Public head: JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_mixed_root_clearance_fences_with_sources

Result: PASS; no source change requested.

I read the complete candidate and its exact dependencies:
- 9a34f17d4b943623883e6cab11b5537d0c92a199, OriginalMixedClearanceSources, including the private source-retaining projected-fence constructor;
- 89f03d127467fe379a04e0f851c2c4863b3fb5b7, the existing root clearance-fence producer;
- c0e55f592f2d647aee4d1664c0ac1817aa31ec7c, the actual projected centre, drift, and signed footprint identities.

The public inputs are the existing original-root clearance inputs, unchanged: the actual original packing P and inner root, no affine ancestor, literal top/q edge, original horizontal shift, positive d, d eventually equal to the actual sphere clearance, and inner-scale/d tending to zero. The proof uses the actual no-ancestor condition to discharge the generic ancestor-rate implication by contradiction; it does not supply that compatibility conclusion as a new assumption.

The retained physical points and IntermediateLensOldChart roles use the same original strict selector as the output finite sets. Exact physical membership is z=0 or an actual retained point. The signed finite set is the true transformed physical set, filtered by the upper half-plane, without inserting a signed zero. Its exact membership is checked against the involutive signed-coordinate transformation. Thus a signed projected zero is allowed as a clean point whenever the actual raw physical set does not map there.

The drift is obtained from the original projected-centre theorem with d/d=1. The direction of the drift is the existing literal value +i for the upper edge and -i for the lower edge. Its later strict refinement is explicit. The physical old-core fences and signed original-window fences are both retained; the latter are rewritten through the existing exact original signed-footprint equality. This preserves the original source maps, root labels, physical clock, and old trimmed union.

The public result contains no target-image, mass-vanishing, class-conservation, or artificial bubble-parent assumption. It is a provenance and geometric-fence producer, not yet a full original-root junction theorem. Its private helper is accessed by an explicit narrow import-all of its defining module; no public/private source inventory is hidden by that use.

Review author: claims_audit, independent of implementation author paper_audit.
