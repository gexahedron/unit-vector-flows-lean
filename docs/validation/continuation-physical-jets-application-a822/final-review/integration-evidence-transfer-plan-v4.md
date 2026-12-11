# Exact integration and evidence-transfer plan

The current prepared API inventory adds the complete proof/evidence branch delta to the full latest-main tree. It preserves every peer path, including excluded archival blob bodies that are absent locally. This is a source and integration plan; it does not grant mathematical acceptance, change blueprint status, or publish anything.

## Pinned snapshots

| Role | Commit | Tree |
| --- | --- | --- |
| Compiled proof source | `e5c73b8dd1ce617983554552d2610fa97e990345` | `3265e65c6b0e1fd2b00ee6911ec033ccd0e27f2a` |
| Current documentation checkpoint | `5a82515527aa267e8621454be7e5471f950d5a36` | `c7b72ed25f2e3b1beeab73694b4060bb5553ed3f` |
| Independently observed latest main | `f8779befa0c7cc301fd3b7066b2db58af613dbd9` | `621ec519d5d93aaaef65a1b9d3007f96eb768208` |

Latest main remains the exact snapshot independently checked in the prior ownership review. Its complete original target action, statement, assumptions and four ordered needs are unchanged. A fresh read of issue #152 still finds only the release, this session’s active claim and its checkpoint; no competing reclaim appears. The observed-main identity and timestamp are recorded in `integration-api-refs-5a825155.json`.

## Exact entry inventory

The compiled proof branch had 89 additions relative to baseline `cd1598997c9a2424672a254c4079ef8789996640`. The documentation checkpoint adds another 50 documentation/evidence files. The full prepared branch delta is **139 additions**, with no modifications or deletions: **25 Lean files, 2 contribution manifests and 112 documentation/evidence files**. The 25 Lean files comprise the 12 unchanged old-core dependency files and 13 application-owned files (12 implementations plus the audit).

Every entry is recorded as path, mode, object type and existing remote blob SHA. The canonical ordered entry-list SHA256 is `a6d51a2bcb466430ceafe0e90d8cd1c65a0e52efb67d531130d268c36874f60e`. All original and final branch paths are listed individually in the inventories, not reconstructed from a partial filesystem checkout.

| File | Purpose |
| --- | --- |
| `integration-plan-5a825155/tree-elements.json` | Exact 139 API tree entries, using existing blob identities |
| `integration-plan-5a825155/entry-inventory.json` | Before/after Git entries, addition status and local body availability |
| `integration-plan-5a825155/all-branch-paths.txt` | Every final branch path in order |
| `integration-plan-e5c73b8/all-branch-paths.txt` | Every original compiled-proof branch path |
| `integration-plan-5a825155/create-tree-payload.json` | Concrete future create-tree arguments with latest-main base tree |
| `integration-evidence-transfer-plan-v4.json` | Hashes of all prepared products and remaining gates |

None of the 139 paths overlaps the 77 paths changed on main, and none of main’s changes touches the validated 3,314-module source closure or protected configuration/checker files. Fifty newly published documentation/evidence blob bodies remain absent from the local Git store. Only commit/tree metadata was fetched with `--filter=blob:none --no-write-fetch-head`; the inventory reads object headers, not those bodies. The remote already owns the blob IDs, so creating the integration tree does not require downloading or re-uploading them.

## Evidence transfer by exact source identity

The source-only helper re-read all **3,314 native project modules** at the documentation checkpoint and compared them to the compiled proof source binding. Every module hash, old-core hash, manifest hash and audit source hash is identical. The full source-closure commitment is `d65e1f4858b66d69c9556b75012de13b24c05a6211060b2b746576bd3f9a24c2`. The five protected configuration/checker hashes are also identical:

| File | SHA256 |
| --- | --- |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |

`bind_integration_source_closure_a822.py` is a read-only wrapper around the pinned source-only function in `review_hosted_evidence_a822.py`. It walks source imports, checks exact old-core bytes and immutable checker identities, compares the full result with the compiled-source binding, and writes a report outside the repository. It does not import compiled payloads, execute Lean or grant acceptance. Use it again against the actual resulting integration commit; a plan for a tree is not evidence that the created tree has those bytes.

## Concrete publication sequence after the remaining reviews

1. Finish corrected hosted evidence validation and the independent review of the actual emitted public/contract types. Bind both reviews to compiled proof `e5c73b8`, the immutable fourth artifact, and the final published review paths.
2. Re-read remote main and the final proof/evidence branch head. Regenerate the full baseline-to-final-head entry list, the source binding and this plan if either head differs. The current payload is deliberately pinned to `5a825155`; it must not silently stand in for later evidence commits.
3. Create a Git tree with `base_tree_sha` equal to the full fresh main tree, applying only the complete proof-branch delta. Add the independently reviewed five blueprint file blobs and any explicitly reviewed action-owned evidence files. Preserve every other main tree entry, including archival blobs and peer changes.
4. Create a true two-parent merge commit with fresh main as first parent and the final proof/evidence head as the additional parent. Compare its actual tree against the planned entries and verify that no other path changed.
5. Re-run the source-only binder against that actual commit. Run the unchanged blueprint builder and final hash-bound scope guard in the isolated integration candidate. Independently review the five-file metadata diff, rendered output, original action/premises and accepted evidence references.
6. Publish through the repository’s normal permitted route, using an expected-main-SHA lease and no force. A main advance requires fresh integration and validation, even if the change appears unrelated.

The API tree construction preserves peer changes by inheriting main’s full tree. It must not be replaced with a tree assembled only from files visible in a sparse or archival-excluding checkout. The separately prepared blueprint guard protects all other active and catalogue nodes, their ordering, all source fingerprints and generated reference fields, and frozen layout geometry; it does not itself accept mathematics.

No commit, branch/ref update, GitHub mutation, blueprint status edit or publication was performed by this preparation. The paper-contract worker has received the integration constraints and is preparing the actual target-only candidate for reciprocal review.

Machine-readable plan SHA256: `cf05109afb25fbaaf0e660c743ca29932f4cf2f2461e0251c3a34098f609caef`.
