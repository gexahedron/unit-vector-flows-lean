# Independent bounded peer-integration preservation check

**Verdict: PASS.** Date: 2026-12-10. Reviewer: `/root/build_basis`.

Compared the reviewed eight-cut commit `10ae4b5d48c232d901ef7fe780785d2b9dca9a7f` with incoming peer commit `84fe85a96c4bd38ac53fa432f9518a33a140c968`, using baseline `b8a70fa9593ce6608692b0c32701b776537c02a9` only to identify the peer-changed path set. This is the short integration check requested after the full preservation audit, not a repeat broad audit or a fresh mathematical/compiler certification.

- Peer file preservation: 195 nonshared changed paths have exactly the incoming peer Git mode/blob IDs in the merged index and no worktree modifications in one batched Git diff. This includes the peer evidence/archive bytes, checked through Git object identity without decompressing or repeatedly rehashing large artifacts. I additionally recomputed actual Git blob hashes for all 14 small production Lean/controller/workflow sources in that set, including the five continuation-value files and the independent marked-band source; all match peer Git blobs.
- Shared semantic integration: the active `continuation-maps--breaking-value-uniqueness` record and its catalogue record are exactly the peer versions, Conditional. Every other one of the 770 active action records is exactly the reviewed eight-cut version. The other existing catalogue records also match the eight-cut snapshot.
- Source/evidence preservation: the peer active source-review entry is exact, all other 770 active source reviews equal the eight-cut entries, every one of the peer's 3140 source-hash entries is preserved, and the complete top-level `continuationBreakingValueUniqueness573d` acceptance entry equals the peer entry. Small actual source bytes were also checked against the peer hash map where present.
- Frozen layout is byte-identical to the eight-cut commit, SHA256 `43e61e7e15f355db6ed07e0a55bf520556fb398254c44423574230edd297a2c0`. No layout regeneration was invoked by this reviewer.
- Final graph has exactly 771 nodes, 615 Formalized, 146 Open, 10 Conditional and 2,122 arrows. Independent DFS confirms no cycle or dangling prerequisite and that all 771 nodes lie in the chosen target closure.
- `vertex-zero`, its retained conditional guard and the still-Open local height curvature record remain exactly the reviewed eight-cut versions. The peer update does not alter that guard or erase the retained square-zero premise.

Intentional shared-file exceptions to whole-file peer equality: `blueprint/atomic/catalogue.json`, `blueprint/dependency_graph.svg`, `blueprint/evidence/complete-source-audit.json`, `blueprint/index.html`, `blueprint/milestones.json`. Their combined content cannot equal the peer's unsimplified 779-node document; the precise node/review/source-hash/acceptance entry checks above cover the shared mathematical metadata. Generated render outputs are root's original-builder responsibility. Peer documentation outside these explicit shared paths was preserved exactly.

SHA256 of the sorted nonshared peer path/mode/blob-ID inventory: `c8b5d38a0199f1e9cebf6a4135639c6f1db78f06f7c038e5cf075c76adcdfbcf`.

No migration, builder, Lean compilation, model consultation, subagent, cache provisioning or artifact execution was used. Only this referee report was written.
