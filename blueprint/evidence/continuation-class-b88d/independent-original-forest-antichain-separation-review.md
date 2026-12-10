# Independent original-path antichain separation review

Source: JainFirst/Unconditional/ContinuationLevelClass/OriginalForestAntichainFootprintSeparation.lean.
Final blob: 9210f03b08baa0ae31e3a31013da58ff6da29c42.

Public heads:
- JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.path_incomparable_pair_distant
- JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.eventually_disjoint_fixed_antichain_tests

I read the complete initial51575c63207dbd87724fd5e8f714d05f7a090a1c and the complete final source. The sole final delta replaces hij.symm with explicit Ne.symm hij in the negative equality case, matching a concrete previously observed elaboration issue. All public statement and guard bytes remain unchanged.

The actual retained path theorem in OriginalForestNearestRetention.lean blob20bccdea9295d716087cb3d3c8294d80f5c8031b was read directly. Its output is an upward original-parent path from the represented descendant to an actual direct child at that same parent coordinate. Appending the actual direct-parent edge gives the full upward path to the parent.

The two nested BubbleChartPair alternatives have the correct directions. In the childRight alternative, j lies below i, so the appended path contradicts hNoJI. In the childLeft alternative, i lies below j, contradicting hNoIJ. Thus the original pair must satisfy the distant-chart alternative, with the original signed scales and source centers unchanged. No pruned forest or artificial parent map is used.

For a finite original-path antichain, Set.Pairwise supplies both directed noncomparability statements by exchanging the two distinct members. The existing bounded affine-footprint separation theorem applies to each pair. A finite eventually_all intersection gives a common tail for exactly the supplied fixed bounded tests. The physical-footprint statement follows by the actual injective real-coordinate map, through the existing physicalBubbleFootprint_disjoint theorem.

The mathematical/source contract passes. The source also applies when frontier nodes are internal nodes of the original forest. It does not assert disjointness for arbitrary moving or growing tests; a slow-radius choice is still needed for those. No maximality, new mass premise, changed-map PDE, image estimate, or class-conservation assumption is added.

This is source approval only, outside the frozen15 inventory. Compilation and exhaustive fresh audit evidence remain pending.
