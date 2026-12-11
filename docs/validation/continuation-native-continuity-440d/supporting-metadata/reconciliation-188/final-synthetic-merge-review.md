# Final independent PR267 synthetic-merge preservation review

Result: PASS for immutable synthetic merge ac3e7f151f83d79c0e868f4949be2a9e5866f75f. The ordinary three-way merge preserves current main's peer #205 and #218 changes while adding the already reviewed native supporting evidence.

## Actual identities

- Current main checked: 6de4399198f148107a8957bfd65688204f14973c; tree 6c6c13cc1f9b137c96d70f7690aeb5913ea7ae76.
- PR267 reconciliation head: dca9aa0beb220ed8e00d9c998060dd46baec4f56; tree 40608bc4a272ad659aaf3b6bd611fb9023ae41b4; exact parents 4fc843ec9d2f84183fd33a174795425c4cffac22 and 188fe6093c418124f56034e20da6e59f71b024e6.
- Actual synthetic commit: ac3e7f151f83d79c0e868f4949be2a9e5866f75f; tree 3fa064068cff4eee7a34c9a75f7484858105a54c; exact parents 6de4399198f148107a8957bfd65688204f14973c and dca9aa0beb220ed8e00d9c998060dd46baec4f56.

The PR API still reported an older base SHA. I used the synthetic commit's independently fetched actual parent list and tree, not that stale field or the mergeable boolean.

## Complete tree preservation

I compared the resolution head against188 and the actual synthetic merge against6de by walking every unequal Git subtree. All26 requested subtree responses were complete and untruncated; equal subtrees were retained by exact Git identity.

Both comparisons have exactly29 changed leaves: two existing blueprint JSON files and27 owned compact documentation additions. The27 additions have identical paths, blobs and modes in both comparisons, and replace no current-main file. There are no other changed leaves.

Therefore every other current-main file, mode and subtree is preserved, including every Lean source, README, compiler/CI controls, peer documentation, live milestones, decisions, historical snapshots, paper bindings, frozen geometry and rendered outputs. No helper or workflow is introduced by this PR.

## Actual combined metadata objects

| File | Current6de original Git blob | Actual synthetic Git blob | Actual bytes | Actual SHA-256 |
| --- | --- | --- | ---: | --- |
| blueprint/atomic/catalogue.json | 6daa43954cb2ec51b70a19cd319b0e040fd32487 | 3f304be3c85bf04d1f5615a5927c942058deed3c | 3272302 | 2a5d4d08c79c7ea5eaab525cc88bdd5c0ab78a5308972bc8fac65c1759dbdcff |
| blueprint/evidence/complete-source-audit.json | 46d7732ab200137b2ce2e15caf8419a93e4b5940 | 83a393796780f29e1feabfb2345faaddf964bc76 | 4466586 | e98599628ef5c7cdf17000d3f97e956fcd90b09cf6434b33d4706bbe2ddbf555 |

I fetched the full actual synthetic objects, independently recomputed their Git identities, byte counts and SHA-256 values, and compared their losslessly parsed contents to the full6de originals and prior approved native record/packet.

All1,296 other catalogue records are unchanged. Every current-main evidence value, active contract, pre-existing source hash and relative map-key order is unchanged. The peer identity-face and preglue-closeness records, packets and source hashes are preserved exactly.

Every pre-existing numeric token retains its exact structural path, lexical representation and numeric-token type, in the same order after filtering the new native packet:115/115 catalogue tokens and5,666/5,666 complete-audit tokens. The new native packet's numeric tokens also match the previously approved packet exactly. No numeric conversion or rounding is involved.

Only the unchanged approved native catalogue record, two identical supporting packets and nine exact source-hash entries are added. The original statement, assumptions, ordered three prerequisites, two explicit conditional producer inputs and all27 supporting anchors are unchanged. Each source record retains activeSupport=[] and zero active-obligation credit. The retired native action is not restored to activeContracts or the live graph.

## Live graph and scope boundary

I independently read current6de milestones, Git9b834f35c7f6dff68d5afb12b0df594d15f2f29e, SHA-256 b0bd5ad0761a600151c3c1f9300ffaa92647444fa4065b8f0c7790f072719a13. Counts are733 nodes,1,875 arrows,612 Proved,109 Open and12 Conditional. The synthetic tree retains that exact file and all current rendered/frozen files. The complete-source-audit counts also remain612/109/12.

Prior reviews176b76ce8825e123c6faa6216809ea8a22aa2141 and82bcb917ed1ea989e4d0badece59171a8f24a507 remain historical records for their pinned baselines. This review establishes preservation of current6de sources; it does not claim whole-repository source equality between6de and the earlier accepted proof producer. The separately recorded current import-closure/source-additive reviews address that distinct question.

No Lean or blueprint build, archive retrieval, workflow activation, ref mutation or new acceptance gate was performed or introduced. This record contains reduced public source/metadata identities, not a raw provider/runtime packet.

This review binds ac3e7f and the exact two combined metadata objects above. If a final owned documentation-only commit follows, verifying its declared additional document leaves and the unchanged combined metadata/live subtrees suffices; no repetition of the accepted proof or this complete metadata review is implied.
