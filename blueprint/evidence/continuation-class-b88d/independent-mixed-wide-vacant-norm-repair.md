# Independent propagated mixed-wide norm repair review

Repository: gexahedron/unit-vector-flows-lean. Source path:
JainFirst/Unconditional/ContinuationLevelClass/OriginalMixedWideVacantLimit.lean.

Old source: 9065bc159bfe1a1dfaab1fc380a95f88a0224079.
Reviewed replacement: ed39775892d8b9465d7b41c9df3e79d93cef779a.
Owner note: 791aacee3fce07225b7868cf46c45f726a1e0e45.
Earlier mathematical review: 72d7b9b00708d765a366abcf4a5cc272e1528154.

I fetched both complete sources and mechanically verified that replacing exactly the local hNorm proof block reproduces the replacement file byte for byte. The public theorem proposition, all other proof code, imports and axiom guard are unchanged.

The old proof attempted a cases/simp reduction of compactBoundaryPhysicalOffset. The replacement explicitly identifies the false branch with x n - proj n, applies the defining distance/norm equality in the correct direction, and identifies the true branch with its negation before using norm_neg. Both branches establish the identical equality between the signed annular radius and the actual physical distance to the existing projected boundary center. No radius, center, clock, target, original map, or hypothesis changes.

This is an approved source-level repair of the same demonstrated representation issue reported for the frozen15 internal vacant consumer. It is not a compiler pass for this isolated follow-on source; the strict compilation and origin/axiom audit gates remain outstanding. No branch or inventory was modified.

Reviewer: claims_audit.
