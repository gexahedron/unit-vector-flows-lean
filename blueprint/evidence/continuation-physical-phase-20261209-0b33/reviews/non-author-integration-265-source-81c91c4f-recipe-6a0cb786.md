# Non-author review: current-main 265-head phase integration and recipe

Date: 2026-12-09  
Reviewer: independent non-author `/root/final_contract_review`  
Action: `continuation-maps--breaking-phase-slice`  
Repository: `gexahedron/unit-vector-flows-lean`

## Verdict and resolved finding

**Bounded source-level GO** for final source composition `81c91c4f762003d3ead701ddfbddbc6551236c89` and recipe `6a0cb786d572b0852ba105c4de1421c1cd1263eb`. The final selected sources, complete declaration inventory, main-preservation boundary, and recipe are consistent. No mathematical/source/gate mismatch was found.

The first candidate pair, source `ecde03ad67782ded89a392540893baf809af5058` and recipe `cb53e43b5bced36569369a001b7920a3b43a889d`, had one concrete metadata defect. Its protected inventory's `dependency_graph.qualification` still described 23 main imports plus a 24th Retained import on b7, despite correct source-derived arrays containing 22 current-main imports plus Retained. I reported this before publication. The parent corrected that single field and repinned the immutable source/recipe.

I independently verified the final correction: the source has the same four ordered parents and differs from the first source only in that one inventory text field. The final recipe differs from the first recipe only in the inherited corrected inventory, its helper's INTEGRATION_SOURCE constant, and derived static-check metadata. The latter updates source/hash bindings and adds the explicit 23-total/22-main counts. All Lean sources, audit code, workflow bytes, contribution, and helper function implementations are unchanged by this correction.

This report does not certify fresh compilation, a complete transitive runtime/artifact graph, or integration-union preparation. In particular, it does not assert that Readback.Main is absent from the integration closure. I ran no compiler, build, dry-run, scope helper, or runtime/cache mutation and moved no active source ref. Only this additive report is published on the private review branch. The action remains Open.

## Final immutable pins

| Object | Commit, tree, or blob |
|---|---|
| Source composition | `81c91c4f762003d3ead701ddfbddbc6551236c89` |
| Source tree | `2aeeb575521f3a1cbf803030e215b2dcf5f2bb32` |
| Recipe | `6a0cb786d572b0852ba105c4de1421c1cd1263eb` |
| Recipe tree | `5c2bafbb54ca6cfb82e9731d8a4313c62f7132e9` |
| First parent: preserved main | `0909d32dacf62934dedf0df23351a2467ad19062` |
| Main tree | `22a6044405957e721e5338363dff831f381d2297` |
| Second parent: equation predecessor | `ce64be11f681e2d7f4a14d503af8c8fc723df174` |
| Third parent: current primary/evidence | `c832ba9a14011effd02779a294a3dbb5f1036d96` |
| Fourth parent: prior published integration | `39ae2ae6ce89eed1782848935ae5cd167c649bcd` |
| Primary proof pin | `5336250ded286a375a9cabe30af952e0053f573a` |
| Unchanged seven-head adapter | `22858b72b688be4eac7aa305832b1b0740c0ab16` |
| Updated integration audit | `38e006f9ea72a210ad29a00774e31a11a457f6d1` |
| Corrected protected inventory | `033f844b2d64f5a3bc7d5488bf4fce7ac687d955` |
| Final helper | `933328559d65a81a6dbadcfe1ccdbb555d1f8d41` |
| Workflow | `29bc3358050a1c5615e30d6a50436b9c8bb1491a` |
| Unchanged contribution | `30022393c48d78513113ae08afbc717bb44a8075` |
| Final static-check metadata | `1050dc86362dc75e9028546102df57d942266024` |

I read the actual Git commit objects. The source has exactly the four parents above, in that order. The recipe has exactly one parent, the final source composition.

## Main preservation and payload identity

Independent Merkle-tree comparison shows that main0909 differs from previously reviewed main b7e3f4be only in its root blueprint entry. Its actual JainFirst, tools, .github, configuration, and manuscript entries are identical. The new composition preserves every existing main path, blob, type, and mode, including the complete current blueprint.

The expanded composition difference consists of 803 added leaves, confined to exactly four owned prefixes:

| Prefix | Added leaves |
|---|---:|
| JainFirst/Unconditional/ContinuationEquationContinuity/ | 59 |
| JainFirst/Unconditional/ContinuationPhysicalPhase/ | 38 |
| blueprint/evidence/continuation-physical-phase-20261209-0b33/ | 103 |
| blueprint/evidence/continuation-physical-phase-0b33/ | 603 |

No pre-existing main file is modified or deleted. Historical evidence is preserved as data; copying it does not make it fresh acceptance evidence.

The entire predecessor namespace subtree is `85fa6afba4e58826e0216eb71d47ec373f7e4391` both at ce64 and in the composition. All 59 files, including its 57 Lean sources, are exact in path, mode, type, and blob. All 36 current primary phase files are also exact. I additionally compared the complete primary directory against proof pin5336250: every file matches, including the 33 implementations, primary Audit, NativeCoreAudit, and CONTRACT.

The composition's two additional phase files are precisely the unchanged adapter and the updated integration audit. The recipe adds only the owned workflow, owned helper, exact CI contribution copy, and static-check record. It changes no Lean source, audit, current source inventory, shared gate, or main file.

## Source-derived imports and corrected comparison packet

I read the actual source bytes for all 34 implementation owners and all 57 predecessor Lean files, and derived their imports independently.

Every owner blob and ordered import declaration matches the protected inventory. The recorded topological order covers exactly the 34 owners and places all owned imports before their consumers. The contribution's owner list and sole separate EquationIntegrationAudit root match exactly.

The current direct external project inventory has exactly 23 modules: 22 from main0909 and Retained from the exact copied predecessor. Its ten package imports also equal the source-derived set. For all 51 distinct predecessor external project imports, the source-derived import set and every imported-by relation match the inventory.

I independently resolved the actual Git entries for all 23 direct phase imports, all 51 predecessor external modules, five gate/configuration pins, and 23 existing main workflow pins: 102 checks, no mismatch. Each predecessor external module retains the same blob and mode between ce64 and current main. These are direct-source checks; transitive runtime and compiled artifact compatibility remain separate.

The corrected mechanical packet from helper `eceb48a67a2eb8b44b7eb6c2c85ccfeda031eff4` is preserved at subtree `d0a1a1685570bfbb6095e1bae6ae0a15b401f7e4`. Its source-comparison JSON, blob `6be3245203f5a2954e1609f002aad7ae06d72ef0`, now lists all 14 actual import declarations across the five changed files. I compared those complete declarations, including public/import-all flags and unchanged imports, with the actual selected sources. They match exactly.

The final qualification text now correctly states 22 current-main imports plus the 23rd Retained import and explicitly leaves full integration source/artifact compatibility to an executable gate.

## Complete audit inventory and unchanged checker

I compared audit `38e006f9...` with the previous 264-head audit `88f773e1587f0b2213b500425e6698907eabc283`.

| Inventory | Previous | Current |
|---|---:|---:|
| Owners | 34 | 34 |
| Required public heads | 264 | 265 |
| Expanded definitions | 57 | 57 |
| Theorems | 187 | 188 |
| Inductives | 10 | 10 |
| Constructors | 10 | 10 |

Every prior head is preserved in exact order. The sole appended head is `JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_componentPhaseTest`, with owner ComponentTest and kind theorem. The full 57-definition body list and owner array are unchanged. The inventory's actual head rows, owner order, definition list, and counts match the audit source exactly.

The complete checking tail is byte-identical. Reverting only the new theorem row, 265-to-264 guard, and descriptive header reconstructs the complete prior audit byte-for-byte. The public export/type checks, full body rendering, actual-origin/private/generated declaration traversal, and recursive checks allowing only propext, Classical.choice, and Quot.sound remain intact. This is inspection of the checking program, not execution of its audit.

## Recipe and workflow preservation

The comparison reference is the actual recipe at published integration `39ae2ae6ce89eed1782848935ae5cd167c649bcd`: helper blob `9f9482d3a86e100e8dc67017e234417436d21387`, workflow blob `484acef89a5182eb3ba68fefef4999c71d0727bb`.

The final helper differs in exactly seven constant lines: MAIN_SOURCE, INTEGRATION_SOURCE, PRIOR_INTEGRATION_SOURCE, PHASE_SOURCE, PROVENANCE_DIRECTORY, REQUIRED_PUBLIC_HEADS, and KIND_COUNTS. The predecessor, adapter, owner list, 57-body count, packet bound, and all other constants remain fixed.

All 12 function blocks and the final module footer are byte-identical: require, digest, read, git_bytes, pinned_bytes, allowed_change, composition_preserves_main, scope, bootstrap, audit_transcript, pack, and main.

I reviewed the retained scope logic. It continues to bind repository, event SHA, branch, ancestry, four ordered source parents, exact predecessor namespace, exact primary files, additive preservation of main, protected source inventory/audits/configuration/gates, complete contribution/plan, and common source checks. Bootstrap, strict transcript corroboration, bounded packaging, and explicit non-acceptance fields are unchanged. The common fresh gate must still build all 34 owners plus the integration audit.

The workflow has exactly five changed lines: three metadata paths, the displayed 264-to-265 count, and its own concurrency suffix v1-to-generic-phase-v2. The reviewed TERM wrapper, 270/310-minute limits, one worker per job, 10,000 MiB admission, original cache keys, read-only permissions, branch restriction, cancellation policy, and existing saving/upload conditions are unchanged.

The new scheduling generation permits the new run to coexist with the older warm run. Resource bounds remain per job. It does not change mathematical acceptance or qualify either run's cache.

## Independent hashes

I recomputed these SHA-256 values from the actual fetched UTF-8 bytes and matched the final static-check bindings:

| Object | SHA-256 |
|---|---|
| Helper | `ee05a9c12f681a94fa114642f2e232de3e6ff256c258b3b488461d201644fed8` |
| Inventory | `fc9be8f7e45435ac93bf875200239cc12a770a221cf086f164ca5e712e44f338` |
| Integration audit | `65019a4ebc49c5b41f652bf5d2cbe9fda2238cce62bd7c4ab258510c2748cb6d` |
| Workflow | `63bd9c1f2b614c2dca8faa5bc259cceafe38138667dff87eb92c86d9e7332246` |

## Mathematical and executable acceptance boundary

The independent generic-import-cut review at `c2f52eacbb1ade3e89277842d8a9083f5647e709` and primary-composition supplement at `ec56a3f7074207f0f0a5d7b2881d87571d51b8c1` apply to the exact preserved primary sources. The original paper-contract and literal selected-family boundary reviews apply to the unchanged adapter and its same-family interface.

The normalization theorem retains the original statement/proof and InteriorPhaseTest type. The literal twist conclusions expand the original definition. The substantive pullback proof retains the whole original region/radius, supplied isometry, chart inverse, ambient reader, and strip-shift identity. All nine cases still use the same equation-selected family and supplied gauge; no phase/hFeatures premise, finite-dimensional Sobolev assumption, or uniform Floer inverse claim is introduced.

The boundary certificate's own trace-validity radius and the generic nearby consumer's independent OriginalPacketCylindricalWeight premise remain explicit. They do not narrow the phase region or discharge an unrelated weight condition.

Remaining acceptance requires the final source graph's runtime qualification, fresh checks of all 34 owners and the audit, independent inspection of all 265 actual public types and 57 expanded bodies, complete origin/Std3 evidence, and exact artifact/input bindings. The then-current main and exact final tree must be reconciled again before eventual merge. No full integration pass or Readback.Main-absence claim is made here.
