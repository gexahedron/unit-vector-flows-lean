# Independent original postorder frontier review

Reviewed source: b1a1bbe7d02fca90aa9a3d38d7ba8ab9a663944e.
Proposed path: JainFirst/Unconditional/ContinuationLevelClass/OriginalForestPostorderFrontier.lean.
Reviewer: claims_audit.
Status: source-level mathematical and interface review passes; no source correction requested.

## Exact interfaces checked

The source has five public theorem heads and no public definitions, all in
JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest:
child_wellFounded; exists_unprocessed_node_with_processed_children;
processed_frontier_is_antichain; insert_ready_preserves_processed_children;
insert_node_frontier. Each has the corresponding Std3 guard.

I checked the actual original definitions and their orientations in:
- MatchedPhysicalForest.lean, Git blob 9a8b7a17e366134e20c08d76b31102fb5086eb8a.
- PhysicalScaleTree.lean, Git blob 7b2a043c04b8b10c7d70c4e4580ced83cef57a31.
- Pinned Mathlib/Logic/Relation.lean, content Git identity 2650669176ca75bc161e920930ed3a2d5bab4043.

F.IsParent parent child is existence of a literal original parent row for child. Hence Function.swap F.IsParent child parent points upward along the original forest. As a well-founded predecessor relation, that swap permits induction from all children to their parent.

## Per-head reasoning

child_wellFounded embeds this child-before-parent relation into NativeScaleBelow P.scale child parent. F.parent_site supplies exactly that signed ratio limit. The transitivity order is h1 then h2, unlike the reversed order in the existing parent_wellFounded. Existing eventual nonzero scales give irreflexivity; the finite index family supplies well-foundedness. There is no assumed acyclicity or new rank.

The ready-node theorem performs that well-founded induction. If an unprocessed node is not ready, the negated readiness proposition yields an actual unprocessed direct child, which is an admissible predecessor for the induction hypothesis. It never removes or changes a parent row.

For processed_frontier_is_antichain, I checked the actual ReflTransGen constructor:
tail takes an existing path i to j and one edge j to k. The last edge here means F.IsParent k j. If k is processed, downward closure puts j in the processed set. The induction hypothesis identifies i and j; then the defining frontier condition for i forbids its parent k from also being processed. This correctly eliminates every nontrivial upward path between distinct frontier nodes, in the same orientation consumed by the reviewed antichain footprint-separation source.

The ready insertion theorem uses only the genuine direct-child readiness condition for the new node and the old downward closure for old nodes. Every child lies in the enlarged finite set.

The exact frontier-update identity removes the new node's original direct children from the old frontier and inserts the new node. A new node cannot have a processed parent: closure would force the node itself to have been processed. A self-parent row is forbidden by the existing parent_wellFounded. Other old frontier nodes remain precisely when they are not direct children of the inserted node. Both Finset.mem_insert case splits have the correct equality orientation.

It is sound that the frontier identity itself does not require readiness. Readiness is needed separately to preserve downward closure, and is supplied by the preceding theorem. The source does not silently infer that condition.

## Scope and acceptance boundary

This establishes the finite combinatorial postorder invariants on the unchanged original forest. Together with the already reviewed original-path antichain separation, it supports fixed bounded footprint separation for a real frontier. It does not construct cuts, caps, growing radii, uniform target estimates or the class-conservation induction. No modified-map PDE or homology conclusion is assumed.

The five-head inventory and source reasoning pass independent review. Strict compilation, exact-origin enumeration and recursive axiom/type audit of this new follow-on source remain pending. No branch or current frozen inventory was modified.
