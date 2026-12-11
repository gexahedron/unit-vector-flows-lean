# Independent review: actual postorder frontier and local restoration

## Exact source bindings

1. OriginalForestPostorderFrontier.lean: old b1a1bbe7d02fca90aa9a3d38d7ba8ab9a663944e; extended 97edf15444029f5fcfbb996dd58054d8ba176df2 (seven public heads).
2. PatchedParentJunctionRestoration.lean: old 016c02c16bc4aaade0770e24a00db072ecdc91d7; extended 3b380ed1803f3da97553bd1f0fb1e998f02ff539 (four public heads).
3. The actual forest/scale primary declarations were independently fetched at accepted merge 0a6fe2edc75fc4c4c397a22d053b926a1aa0ea87: MatchedPhysicalForest.lean9a8b7a17e366134e20c08d76b31102fb5086eb8a and PhysicalScaleTree.lean7b2a043c04b8b10c7d70c4e4580ced83cef57a31.

The full candidate files and both old versions were read. Mechanical deletion of precisely the new declaration blocks and appended guards reconstructs each old file exactly, including its original proof bodies. This is source-level review, not compiler acceptance.

## Original postorder structure

All seven frontier theorem contracts are faithful to the original forest. Child-first well-foundedness is derived from the genuine signed scale order on the finite original node family, using its eventual nonzero scales; it does not prune the forest or posit a chosen traversal. This gives a ready unprocessed node whenever any node remains unprocessed.

The processed set is closed under original direct children. Its exposed nodes have no processed original parent. The path-antichain proof follows the original upward path: if its endpoint is processed, child closure propagates membership backward, and any nontrivial first frontier edge contradicts that node's exposed-parent condition. Insertion of a ready node preserves child closure. The original frontier update formula retains exactly the old exposed nodes other than this node's direct children, and inserts the node itself.

The first new theorem shows that every actual direct child of a ready unprocessed node is already on the exposed frontier. It uses the literal Option-valued parent function to identify any alternative recorded parent with this same node. This is actual parent uniqueness, not an extra graph axiom.

The second new theorem gives EXACTLY the classification consumed by OriginalFrontierParentReadback.lean8c06930c7008c54765d0441697584b3f7529b93a. A frontier node is either an actual direct child or distinct and incomparable in both original upward-path directions. An upward path from that frontier node to the ready node must end at one of the ready node's processed direct children; the exposed-frontier path argument forces that child to be the original frontier node itself. Conversely, an upward path from the ready node to a processed frontier node would imply the ready node was processed by downward closure, a contradiction.

Thus the structural premise needed for all-frontier local parent readback has a genuine finite-construction producer. It is not assumed for an arbitrary set, and no physical separation or analytic estimate is hidden in the combinatorial statement.

## Local original-junction restoration

The new fourth restoration head keeps the old cap matching, finite cap shrinkage, original strict-probe convergence, parent-map continuity, and away-from-attachments TLU premises unchanged. It replaces the global exterior error by the precise local statement: for EACH q in S intersect F, there exists a positive FIXED radius r(q) with an eventual error estimate on S intersect ball(q,r(q)) outside the child cuts. Neither r nor the eventual index is asserted uniform in q.

The proof intersects three neighborhoods: original exterior-probe control, matched-cap control, and the newly supplied local exterior approximation neighborhood. Points in a child cap use the same matched-cap bound. Points outside every child cap use the original-probe neighborhood plus the local approximation error; the distance triangle gives the requested target neighborhood. The existing OriginalWholeMarkConvergence consumer then supplies whole-domain TLU. All radius inequalities follow the correct nested-min directions.

This formulation is appropriate for a global finite-frontier complement: unrelated frontier cuts may change the map elsewhere, while actual distant-chart geometry can keep them outside the fixed local parent neighborhood. That geometric locality must still be produced; the theorem does not infer it from away-from-attachments convergence alone. No PDE, maximality, energy estimate, or final TLU premise is imposed on the modified map.

## Verdict and remaining use

Both extensions pass independent source and mathematical contract review. No correction is requested. The original five frontier heads and three restoration heads remain byte-identical. Compilation, actual-origin audits, and construction of the finite surgery state remain separate obligations; these source reviews do not close the continuation level-class action.
