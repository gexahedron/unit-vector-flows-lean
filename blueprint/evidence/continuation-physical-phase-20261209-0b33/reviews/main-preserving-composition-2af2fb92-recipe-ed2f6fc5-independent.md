# Independent review: main-preserving composition and four-parent recipe

**Result: source and recipe GO for the exact pins below. Compiler and complete paper-action acceptance remain pending.**

| Object | Commit | Tree |
|---|---|---|
| Source composition | `2af2fb92c0b5eaa5c0ea8fa27940ccfff51ee3ea` | `e513d0d41c522638d35e2ffb3e87d7b1e9772f03` |
| Recipe descendant | `ed2f6fc550d853897881a61c9130c48a26cc3196` | `f345f52eaa2441ed97016ed35fb07eedd03eb362` |

The recipe has the source composition as its sole parent. The source composition has exactly these four ordered parents:

1. Main: `a82fc0b38e1b6aa4da03ce4247a5380087c3b45e`
2. Equation predecessor: `ce64be11f681e2d7f4a14d503af8c8fc723df174`
3. Current primary phase: `6a60acaa384b50fc4dbe03adcc7ce4791d181290`
4. Prior isolated integration: `1cc2a9dfa125af99febb8852962ba3a5eb546afd`

The base tree is current main. The old integration contributes ancestry and historical metadata, not its stale source tree.

## Complete main preservation

An independent recursive Git-tree comparison passes. It opens every changed pre-existing tree and prunes a subtree only when its Git SHA, mode and type are identical. This covers all existing main files and does not rely on a capped GitHub commit comparison.

The comparison visited five changed ancestor-tree pairs and checked 1,605 identical blob/subtree entries. It found **zero deleted files, zero changed existing files, and zero mode/type changes**. The only additions are four subtrees:

- `JainFirst/Unconditional/ContinuationEquationContinuity/`
- `JainFirst/Unconditional/ContinuationPhysicalPhase/`
- `blueprint/evidence/continuation-physical-phase-0b33/`
- `blueprint/evidence/continuation-physical-phase-20261209-0b33/`

The JSON contains the exact five tree pairs and four added subtree pins, making this preservation check reproducible from immutable Git objects. Existing common tools, CI, workflows, source configuration, paper files and unrelated formalizations are all preserved.

## Exact payload and source inventory

The predecessor directory contains exactly its original 59 files: 56 implementation modules, its audit, contract and original-action metadata. Every blob and mode matches the pinned predecessor.

The phase directory contains exactly all 36 current-primary files plus:

- `EquationPredecessor.lean`, blob `a64b31d1b66bba66cfd05ae608486bc31c8e0946`
- `EquationIntegrationAudit.lean`, blob `c883a7d04c4c77bd67bbf32eb033cb4028b0cba3`

All 36 primary source paths, their order, and their bytes match the pinned primary. Every source payload row in the protected inventory matches the actual tree. The 34 implementation-owner entries have their exact source blobs, no duplicates, and the same order as the contribution and recipe tuple.

I fetched all 34 owner sources and compared their actual import lists with the inventory, including import visibility and `import all` flags. All match in order. The owned topological order covers exactly those 34 owners and places every owned import before its consumer.

All 23 direct external phase source pins match their exact declared sources. The preceding independent review checked all 57 predecessor Lean files and found that all 51 direct external JainFirst source imports exist identically on pinned main. Neither check claims full external recursive-closure or compiled-artifact acceptance.

## Exhaustive audit inventory

| Scope | Implementation owners | Required heads | Expanded definitions | Theorems | Inductives | Constructors |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 33 | 257 | 55 | 182 | 10 | 10 |
| Integration | 34 | 263 | 56 | 187 | 10 | 10 |
| Native core | 12 | 49 | 7 | 42 | 0 | 0 |

The protected inventory's complete ordered 263 head triples and 56 expanded-definition names exactly match the executable integration audit arrays. The integration audit's complete checking tail matches the corrected primary audit byte-for-byte. The native-core audit remains unchanged.

The integration audit retains its historical derivation header. Current composition, main, predecessor and phase pins are recorded explicitly in the protected current inventory and recipe; no equality with an older selected witness is asserted.

## Strengthened recipe

Reviewed blobs:

| File | Blob |
|---|---|
| Owned evidence helper | `1c1b3022b0399bdb16cb0bb522732826153e6f71` |
| Owned validation workflow | `fe66bb06147beb1a5433f94bd77033e6aadd382a` |
| CI contribution and protected contribution | `30022393c48d78513113ae08afbc717bb44a8075` |
| Protected current inventory | `ae6e9911079240152cc2d2e5f4e9e93097d8724d` |
| Root's separate preservation review | `6b857b08be51e038ada0299ece4cdfe196f0487f` |

The new `composition_preserves_main` guard accepts only additions under the four exact source/evidence prefixes. It parses NUL-delimited `git diff --no-renames --name-status` output, rejects every non-addition, compares the exact predecessor namespace recursively, and checks all primary source paths and bytes.

The helper binds `MAIN_SOURCE`, the exact four parent commits in order, and the current protected metadata. All earlier event/branch/repository, ancestry, clean-checkout, descendant-scope, protected-audit/gate/configuration, exact contribution/plan, owner-listing and common source-check guards remain.

The complete `bootstrap`, `audit_transcript`, `allowed_change` and utility functions are byte-identical to the independently reviewed prepared 263-head recipe. The complete `pack` function reconstructs the earlier function exactly after reverting only the schema/main-source/four-parent provenance fields. No checking logic is removed.

Relative to that reviewed 263-head workflow, the workflow changes only its three current metadata paths. Branch restrictions, permissions, cache identity, verified bootstrap, serialized worker, swap, unchanged common `--fresh` build, bounded evidence packaging and output-upload commands remain unchanged. The CI contribution is byte-identical to the protected contribution.

## Recipe delta and historical evidence

The recipe descendant adds exactly six files: the owned helper, workflow and CI contribution; the root's preservation review; and the two already-pinned moving-instance review files. It changes no implementation, audit, protected inventory, common gate or existing-main file.

All primary dated evidence subtrees and the complete local-evidence subtree are preserved exactly. All three historical integration metadata subtrees remain byte-identical. Every prior isolated-integration review is preserved: 14 old review entries are identical, with only later additions. The two newly included moving-instance review blobs match the reviewer's originals exactly.

## Acceptance boundary

This review approves the exact source composition and recipe for validation. It does not certify the 34-owner compiler run or the complete phase action. No Lean process was launched, no new compiler receipts were accepted, no workflow was triggered, and no primary/main/integration ref was changed during this review.

The unchanged common fresh gate must validate the exact candidate and its actual transitive graph. Complete review still includes all 263 full public types, 56 expanded definition bodies, actual-owner and recursive Std3 transcript, and the original-paper contract. The action remains Open. Before any eventual merge, recheck then-current main and the exact final tree; never merge the old isolated 1cc tree directly.

The reviewer authored the initial isolated integration helper and several phase sources. This is independent review of the parent's new composition and strengthened recipe delta, not non-author acceptance of the full mathematics.
