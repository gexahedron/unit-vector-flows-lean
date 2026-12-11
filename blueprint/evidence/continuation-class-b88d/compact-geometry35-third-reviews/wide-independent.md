# Independent review of the geometry035be mixed-parent wide repair

PASS, bounded to source repair. The candidate still requires its actual compiler rerun and fresh audit.

I read complete old source3902d0242b3729d383be28748905023a054fe6d6 and candidatefde82dd3a4994dd4e3b3ee5a4440ae633c866c63, plus both complete owned primary diagnostics in3d68cf987d88e9dbf2df7a99b56e4e503c3c9d1e. Owner3b6c76e4545e3acc175dff3a6b30baed21ff2508 and machinec4f506ac2003f482a4bd6a9b8b658767dbfe9aed describe exactly the two observed failures.

1. The existing clearance hypothesis has the index sigma(eta n), while its target uses clock n. The added change unfolds the already-defined clock := sigma compose eta in that hypothesis. The same lower/upper clearance simplification then uses the exact intended index; it introduces no extra selection or geometric fact.
2. The existing signed-membership hypothesis retains an applied embedding record. Copying that hypothesis and changing its right side to the literal zero-pivot offset exposes exactly its definition. Simplifying zero_add and add_zero then gives the required offset-plus-zero form, with the same F, F0, sign and source point.

Both complete replacement blocks occur verbatim in comparator sourcef6179761f22c7972ae1095809eca28748a91bf7c. I reconstructed and hash-verified the three canonical raw parts from manifest30292f62ca204c7eb3b13e382f1d0e8917d04c57. The exact complete log records that comparator's normal build success at line3412, taking53 seconds. This is evidence for the two proof patterns, not fresh acceptance of this candidate or of the failed overall run.

I also fetched the defining primaries at exact035be:
- CompactBubbleBoundaryRootMixedCleanBranches,69af2af6216881181da22e9a2f8f74ddf3508251: the embedding maps z to pivot + compactBoundaryPhysicalOffset top z.
- CylindricalBubbleMixedAttachmentGeometry,2f6129cb848873db3ded38951a8a81c68639422c: clearance is c.im on the lower edge and1-c.im on the upper edge.

Applying only the two recorded replacements reproduces the candidate exactly; reversing them reproduces the entire old file exactly. The complete public header is unchanged and its independently computed SHA256 is22455aa05173d3a72b2a7de680b271f228c7af41553bbdcde922cd1ca2889cdb. All section binders, imports, options, namespaces and guard/axiom-print tail are unchanged. There is one public theorem and no material definition or new declaration.

No mathematical hypothesis, original map, selected clock, true finite-source provenance, nearest-parent comparison, or retained mark changes. No independent source correction is requested. No build, extra fixture, branch, workflow or control mutation was performed.

Independent machine record: d334b649c836e0e06c280d428206c738e7ef16fd.
