# Owner checkpoint: original probes outside all direct child cuts

Proposed source:
JainFirst/Unconditional/ContinuationLevelClass/OriginalAllChildExteriorJunction.lean
Source blob: e8b17837948a81a7a99e150aa18bd2cad4fbe134.
Public theorem:
JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_child_exterior_junction_clock.
Independent source review: 95df3e1988f1653de524efe368e95a3408e6de1a.

## Actual producer and exact clock

The theorem invokes OriginalCylindricalCommonJunction.exists_common_all_edge_junction_clock once. That source is 32cb402fc560ace43df8f9ce8952cb7688434da2, independently approved by 2a290803a7c48446d35dc0321b2499ad22f157dd. The returned strict sel and P.packing.subsequence composed with sel are retained unchanged.

Only the original all-site packing, original energy cap, actual matched forest and its nearest-row certificate precede that choice. No per-edge limit, mass estimate, chart confinement, or target-image conclusion is supplied as input.

For every represented parent attachment q, every subsequent strict tau and every physical probe, the statement permits independent growing radii for each original direct child at q. Each such radius tends to infinity and satisfies rad(child,n)*abs(child scale)/abs(parent scale) tending to zero. The probe approaches q in the actual signed parent coordinate, is eventually in the physical closed strip, and lies outside every child's full circle or signed full rectangle, selected by that child's original actual shape.

## Removing nearest-child selection

If convergence failed, the existing Filter.not_tendsto_iff_exists_frequently_notMem criterion yields a strict subsequence remaining outside a fixed target neighborhood. OriginalProbeSelection.exists_strict_nearest_finite_probe selects one fixed child from exactly the finite family whose original parent row equals (parent,q), with comparison against every member of that family. The common per-edge conclusion applies on this internal refinement. Its eventual target membership contradicts the bad subsequence.

Thus neither a nearest child nor another selector occurs in the final convergence conclusion. Every original direct child at the same mark remains in the exterior premise, including plane and boundary children. Attachments at other marks are not inserted into this finite family. The represented-attachment condition is literal existence of an actual direct child; this theorem does not assert minimality of stored attachment sets.

## Acceptance boundary

This completes the source-level analytic input for physical probes outside the union of the scheduled direct-child cuts. Turning normalized parent-domain probes into physical strip probes, matching these full exteriors with the concrete complement support, constructing the cuts and caps, and performing the finite class induction remain separate producer obligations. The theorem supplies no PDE for a modified map.

The new source has one public theorem and no public definitions. It is an isolated follow-on candidate outside the frozen15 inventory. The independent mathematical review passed, but this source and its follow-on dependency closure have not yet passed strict compilation or the exhaustive origin/axiom audit. No branch or inventory was modified by this agent.
