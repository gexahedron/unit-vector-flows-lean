# Recovered source-graph compatibility review — 9 December 2026

## Finding

The two changed pre-existing main modules, `DiscCollarPreglueCloseness.RadialFromCapture` and `DiscCollarPreglueCloseness.Shell`, are outside the exact current phase integration import closure. The recovered complete graph, its source files, the later import-preserving source deltas, and the current root manifest establish this through **`e422929e8f5cdd655307041c5e68370f1b54d6d0`**, not just the historical producer.

This closes the source-import membership condition left unresolved in the earlier main-preservation reviews. It does not accept compiled artifacts or promote the phase or equation action.

## Complete original graph

The read-only local inventory is `integration-graph-ecde03ad/graph-inventory.json`: **1,764,113 bytes**, SHA256 **`da49de67685a53273a4a5fa3a52901b553ec591c6773af1a75ceec6a4ae9e14a`**. An independent parser checked all **3,193** recorded source files against their SHA256 values, Git blob IDs, original Git tree entries, and comment/string-aware project-import lists. There were no mismatches or missing import destinations.

DFS from the exact **34 implementation roots plus EquationIntegrationAudit** reproduced the recorded **3,191-module order**. Its partition is 3,100 original-main modules, 56 predecessor implementations, 34 owned implementations and one integration audit. The two extra inventory rows are comparison-only `Audit` and `NativeCoreAudit`; they are not counted as integration closure members.

Neither disc module occurs as an inventory row, an ordered closure member, or an import edge. This conclusion uses the complete inventory, not the partial remaining-module plan or borrowed-artifact records.

The materialized source `ecde03ad67782ded89a392540893baf809af5058` and source commit `81c91c4f762003d3ead701ddfbddbc6551236c89` share JainFirst tree `3cace9addc0f62be635872ab7cd8179fd00ac37b`. The original analyzer was read and hashed, not executed; its normal execution writes output files. This review made no local writes.

## Binding to the actual producer

1. **81c91c4f → 36152f99:** exactly ten changed Lean files, all under the owned phase namespace. Reading their full current sources confirmed that every project-import list is identical to the verified original list.
2. **36152f99 → 09e993bc:** the entire JainFirst tree is identical, `3668358ab70ae38ddb5444417aba091f1f9c0302`.
3. **09e993bc → e422929e:** exactly three Lean files each add the single command `open JainFirst.Unconditional.ContinuationBreakingPreglue`: CompactNativeContinuity, MovingNativeContinuity and PaperReferences. Removing that exact line from each fetched source recovers its original bytes. The other four changed paths are dated evidence additions. No imports, manifest, gate or predecessor sources change.
4. The complete parsed current contribution manifest equals the original contribution, including ordered roots and audit. Its Git blob is `30022393c48d78513113ae08afbc717bb44a8075`.

The actual producer tree is `782a69147e0a2ed937ee3e545b624e8c7e6fb8a9`, with JainFirst tree `00e4d642bc9129405cc2b791af36328954196a30`. Therefore the same project-import closure applies. This is not proof-byte equality across the repairs and supplies no fresh-build credit.

The ten earlier source changes are pinned below; all have unchanged project imports.

| Module in ContinuationPhysicalPhase | Original Git blob | 36152f99 / 09e993bc Git blob |
|---|---|---|
| CompactPhase | `6f6e023c978089b07621a9c61bab37d20a30d1d4` | `4bc6dcc539e97b1ab5f389447cbb0adc3856c061` |
| CompactReference | `83018c21904d67b8bcdf776cb0e5eca5474ac12c` | `89ca856de32a1f6686d4330fccd8c45e1517bd98` |
| LinearSlice | `ef85aa1448a4db5f1cc494fcb1b547ae9b9e25cf` | `fb7ce00a9866e6707f35fdae609e114c7e090f8f` |
| MovingPhase | `8a32c3123a25c89637c0d1188d00464c5448f905` | `906948ccfecbd605715368429d021553ab726ae8` |
| MovingReference | `7e49abc1a058ad7cb2cd21c35f36fb2812c131e9` | `327bd94f33f9b15c40be157918aaac6bfc3f668e` |
| NativePhaseContinuity | `c210a7ce0333bb8c7c32351c2b8651b7004e32ac` | `fa200490372a93b546886fbad389beb22112b6da` |
| PaperPhaseContract | `d215c034ddb5a9876a06c9e3209d10e2d32979ff` | `8c9e9744541db6b7852aefee8445fbfc108b19b6` |
| PhysicalPullback | `64e54bf01365b5d12a6e5c13cea10f73e62a03ad` | `0b3a975815ce1f6f50c06df608ef40eee4ca76d8` |
| ReferenceComponentTest | `03ed59a0f6246f78a86d16fcf0953daeb5bd37ad` | `d169343c960604bb210a44c99ad09bcb90b1a8a6` |
| ReferencePhase | `be3bbd587b24b8f1ee9cad821c26f158245f9770` | `ff6991a991a512a87ba6aa12d525920748017118` |

The companion JSON pins the three new namespace changes, every compared import list, and the original/current source trees.

## Current main and prerequisites

Actual main was confirmed as **`f733b04cb5f19babacbc90228efbb5179a9dc8e4`**. The previous reviewed main `14389c1bebb71335e2ad8bbecb51409c475c9fc8` advanced to `c39877ec962607286ee8e297755c5ac21003944c` through 55 additions, including nine JainFirst files for the conditional v2 algebra reduction; no existing path was modified or deleted in that interval. The canonical `paper/` tree is unchanged; the new research manuscript is an added document under `docs/research/`.

The final c39877ec → f733b04c step is the parent's single owned coordination-paragraph update, with one line added and one removed. No proof source changed.

A fresh bounded Merkle comparison from the integration's original main `0909d32dacf62934dedf0df23351a2467ad19062` checked changed subtrees under `JainFirst/`, `.github/`, `tools/` and `ci/` (26 nonrecursive tree reads). The **only modified pre-existing Lean files** are the two disc files above; there are no deletions. All other differences in those prefixes are peer additions, recorded exactly in the JSON. In particular, the original CI/gate code, existing workflows/configuration, AGENTS, root JainFirst file, toolchain, lake files and canonical paper tree remain unchanged. The two disc files retain the same new blobs already identified by the earlier main review.

PR **#134** remains **open, draft and unmerged**, at exact head `ce64be11f681e2d7f4a14d503af8c8fc723df174`. No predecessor archive was accessed or published. Its mergeability was still being recomputed, so no conflict conclusion is drawn from that field.

The catalogue at blob `357a5864d369a981a88839c9e0b838ea2711d889` still marks both `continuation-maps--breaking-equation-continuity` and `continuation-maps--breaking-phase-slice` **Open**. Uniform frames remains proved. The coordination file still records the sole active phase claim for session 0b33 and the explicitly released prior 6c82 investigation.

Current coordination pin: `blueprint/coordination.md` at `f733b04cb5f19babacbc90228efbb5179a9dc8e4`, blob **`98b5e39e8cefc062200a1d7bac01990fe308f8ad`**. The exact prefix `Continuation physical-phase 0b33 progress (9 Dec):` occurs once, on line 20; the active ownership paragraph is line 18.

## Landing and acceptance boundary

The source-compatibility obstacle from the two changed disc files is resolved for this exact producer. Preserve then-current main and all peer additions in a fresh main-based owned graft. **Do not directly merge the isolated integration branch**, whose source base predates those additions. The primary delivery continues to exclude the peer equation namespace and the equation adapter/audit unless separately integrated with its own explicit predecessor boundary.

This report was produced by `/root/claims_review`, who authored some phase modules and integration tooling. It is a source/provenance review, not an independent non-author mathematical or compiler review. No Lean execution, artifact admission, cache/receipt mutation, theorem-type/body acceptance, axiom-audit acceptance, main/primary/integration ref update or action promotion occurred. Those acceptance checks remain separate.
