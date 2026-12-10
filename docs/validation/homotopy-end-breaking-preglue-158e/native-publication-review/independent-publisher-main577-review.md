# Independent review of the additive main advance and revised publisher

**Decision: PASS for the exact revised publisher and workflow below.** The original mathematical acceptance, accepted native execution, and fourteen output hashes remain unchanged. This targeted addendum supersedes only the publication-main lease and publisher-source pins in the earlier publisher review, which remains useful history.

Reviewer: independent contract-review agent `/root/resume_contract`.
Date: 10 December 2026.

## Separate immutable roles

| Role | Commit |
|---|---|
| Reviewed proof/native main | `844de0b8beaa113bbe1dacbf871737da4f50b42b` |
| Actual accepted native baseline B | `2f85c29a094b0df8f9be089a619ea48edd1866dc` |
| Current publication-main lease | `57721fb0fd8483fda57451baae12a994f5db7b20` |

B retains tree `74f5a305bd340537a59aa10a74da3d89dc742c8e`. The publication main has tree `51ca66801e63b09e44e87cd326f98b4bbb79eade` and parents `844de0b8beaa113bbe1dacbf871737da4f50b42b` and `49467d25dad0d6b9d6168fb22afe84beb82a64af`.

The old lease correctly stopped activation when main advanced. The owned branch remained at B. The amendment adds a separately reviewed current publication lease; it does not relabel the earlier native execution as a build on the new main.

## Independent complete delta verification

I fetched the immutable new-main commit and its complete top-level tree using the GitHub connector. Exactly three top-level subtrees differ from the previously reviewed main: `JainFirst`, `blueprint`, and `ci`. Every other top-level file and subtree is identical, including the manuscript, AGENTS, toolchain configuration, common tooling, documentation, and existing workflows.

I obtained nontruncated recursive trees for all changed subtrees and compared all non-tree entries, including Git mode, type, and blob identity. The old complete JainFirst tree was reused from the accepted current-source review. The result is:

- Exactly **198 added regular 100644 blobs**.
- Exactly **16 new Lean files** under `JainFirst/Unconditional/ContinuationLevelClass/`.
- Exactly **181 new evidence files** under `blueprint/evidence/continuation-class-b88d/`.
- Exactly **one new contribution manifest**, `ci/lean/contributions/continuation-class-junction-b88d.json`.
- **Zero modified or removed inherited entries**.

The complete tree-derived additions agree exactly with all 198 entries in the GitHub compare response and the separate native manifest `main-advance-844-to-577.json`, SHA256 `ff248a82bbf40b4f98fdbc1a93e777ff045910b0ee8e1055763f38cff0c05f8c`. This conclusion is based on complete tree comparison, not a sampled diff or display-limited patch.

The change contains no overlap with accepted native, owned, output, or protected input paths. The original active graph is unchanged at 688 nodes, 1697 edges, 605 Proved, 79 Open, and four Conditional. None of the earlier source or mathematical acceptance needs to be weakened, and no new native or Lean build is required for this additive-only advance.

## Exact revised control pins

| Repository path | Bytes | SHA256 | Git blob |
|---|---:|---|---|
| `tools/lean/homotopy_end_preglue_publish_158e49.py` | 33028 | `87b11865d5aa916183938bbb43b1b111e8c87ed666f0c31fd354f0c03d983ae2` | `03035f33d70c44d6951caa88b5aec76c3436b6ed` |
| `.github/workflows/homotopy-end-preglue-publish-158e49.yml` | 3329 | `d116b10710480dc869e4d8872c6e90ae0a861e3209ec14f291dd6ec44ec6c92d` | `af196515cfec151776c252f6b6a88ed9052617da` |

I fetched the exact previously accepted publisher blob `ce0c90d972f664a164bacdf35d57d3b045a5419c` and compared it with this revision. The source changes are confined to:

1. Explicit publication-main and tree constants, separate from proof/native MAIN.
2. A complete raw no-rename Git-delta check against the pinned additive-main review.
3. The request's explicit publication-main and review binding.
4. Current publication-main leases and distinct receipt/result fields.

The new delta check requires correct immutable endpoints and tree, ancestor relation, exactly 198 regular additions, the 16/181/1 category counts, exact sorted manifest equality, and no collision with any path tracked at B, any output/protected path, or any owned publication prefix. Any inherited edit, removal, unexpected mode, path collision, or unreviewed addition is rejected.

I independently executed only this read-only check against the genuine fetched Git objects and pinned manifest. It passed and left HEAD at B. I checked final Python syntax and exact control hashes. I also fetched the previously approved workflow and verified that the new workflow differs by exactly its one publisher SHA256 pin.

## Unchanged acceptance and execution boundary

The existing native-output review `ae825d3120551e822bee409c3e62bc8b62ebb642` remains valid unchanged, including its fourteen byte maps and authentic generation timestamp `2026-12-10T19:53:59.532169+00:00`.

The publisher still requires H to be a direct child of B with its exact allowlisted activation delta. It still replays the real promoter and unchanged builder at detached B, preserves B-bound acceptance metadata, permits only the documented single embedded timestamp-value normalization, and checks all fourteen complete output hashes. The source, header, peer-record, routing, evidence, staging, commit-parent, and ordinary non-force PR-branch push guards are otherwise unchanged.

No hosted identity was simulated, no publisher main function was run by this reviewer, and no commit, push, merge, or ref update was performed. The later hosted replay and published commit must still be inspected. The subsequent merge must retain the independently verified peer contribution on main.
