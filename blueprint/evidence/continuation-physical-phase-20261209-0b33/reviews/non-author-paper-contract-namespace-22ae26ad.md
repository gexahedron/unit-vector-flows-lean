# Non-author review: observed PaperPhaseContract namespace repair

Date: 9 December 2026. Reviewer: `/root/independent_signed_phase_review`.

## Decision

**Source GO** for primary helper `22ae26adfe77c13985f3ca9af270aec517201d19` and integration composite `5192625bbbd7b4fbcc697c7ec855724b92cd1542`. The only source edit adds the existing `ContinuationBreakingPreglue` namespace to the open commands in `PaperPhaseContract.lean`. It addresses the actual missing-coordinate diagnostics without changing any written mathematical declaration or proof.

This is a bounded source and composition review. It supplies no successful compiler result, fresh receipt, exhaustive audit acceptance or artifact admission. The next actual build determines which downstream diagnostics disappear after name resolution.

## Original terminal evidence

I independently fetched run [48413426335](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48413426335), job `148694927979`, and the complete original decoded job log. Run metadata binds completed/failure to exact source `0e2dbe9f13c0ee7ce0ffb13b9c59342b2d561656`, tree `3531c203426945cbd00499b714f5272b032bbb5b`.

The independently recomputed log binding is:

- SHA256: `388d04e22da5047e25622d69f1eea44d4a647ecb4a880bc28058122fd21727c4`.
- UTF-8 bytes: 141,687.
- JavaScript characters: 141,585.
- Newline-split entries: 1,149, including the trailing empty entry.

There are exactly 39 owned Lean errors, all in `PaperPhaseContract.lean`. The first is the unknown `ChordFlowCoordinates` binder at 167:7. The same missing identifier appears at 264:7, 351:43, 352:43, 435:43 and 436:43. I read the entire compiler diagnostic section, not only the first line.

| Diagnostic category | Count |
| --- | ---: |
| Unknown ChordFlowCoordinates | 6 |
| Stuck typeclass instance | 8 |
| Unknown dependent declaration | 23 |
| Stuck universe constraint | 2 |
| Total owned Lean errors | 39 |

The subsequent missing declarations and metavariables follow failed coordinate binders in the source dependency order. They are consistent with that cascade; this source review does not pre-accept their repair. The separate generic `error: build failed` line is not a fortieth owned Lean error.

There are no owned Lean warnings or deterministic heartbeat-timeout diagnostics. The log records `CompactNativeContinuity` built incrementally in 105 seconds and `MovingNativeContinuity` in 270 seconds. These events corroborate progress of the preceding strip-qualification repair but are not strict fresh receipts. The saved packet reports terminal job completion at 22:23:30 UTC and explicitly retains failed-build/incomplete-fresh/incomplete-audit status.

## Original declaration and exact repair

I fetched and reread all 612 newline-split entries of the failed `PaperPhaseContract.lean` source. Its blob is `8c9e9744541db6b7852aefee8445fbfc108b19b6`, 31,199 UTF-8 bytes, SHA256 `9e601688858f9516a920a7394e8af72f4826f1067e483349f24095d3b61e5292`. Its entire text is identical at the failed integration producer and primary base `7811e3f787173a2f748e32bf850ab83c0057bea7`.

The original `ContinuationBreakingPreglue/Coordinates.lean` is blob `770c135374c368da3e083e253de6cb78110927c3`, SHA256 `9debf48f424b06a9e4fa6f86aacf8ba475105ab839ceda8325ddc856fce33b93`. I read its actual namespace command at line 49 and structure declaration at line 71. It declares `ChordFlowCoordinates` in `JainFirst.Unconditional.ContinuationBreakingPreglue`. The failed paper-contract source already imports the needed phase modules but opens Frames without opening that namespace. The existing declaration is the intended coordinate structure, including the original endpoint datum, full matched chord, Hamiltonian flow, inverse family and boundary-compatible chart.

The helper has these exact bindings:

| Item | Value |
| --- | --- |
| Commit | `22ae26adfe77c13985f3ca9af270aec517201d19` |
| Tree | `612451d99921747483fe5fc558cc4dfca6f269f2` |
| Sole parent | `7811e3f787173a2f748e32bf850ab83c0057bea7` |
| Parent tree | `4f0f1ff439127dfd6df702b5d5de36071fe4c86b` |
| New PaperPhaseContract blob | `00d1e51b4b3bcd13ef13c659b38b5eb24e459581` |
| New UTF-8 bytes | 31,256 |
| New source SHA256 | `a9b6b52e2608fe0240a722901e75e6595409881793ee3b4dd2f76d6b0a73774d` |

At new line 33, immediately after the existing Frames open, the helper adds exactly:

```lean
open JainFirst.Unconditional.ContinuationBreakingPreglue
```

I independently verified that inserting this one 57-byte line produces the entire new source exactly and that deleting its unique occurrence recovers the old source byte for byte. The Git commit records one addition and no deletions in one file. Every import, declaration header, definition body, proof, local instance and option remains unchanged. In particular, `autoImplicit false`, `maxHeartbeats 6200000` and `synthInstance.maxHeartbeats 240000` are preserved.

Adding an open command supplies name resolution. Preservation of written source does not assert equality of accepted kernel terms with the previously failing file; the actual elaborated statements and bodies still need the planned compiler/audit review.

## Mathematical contract and inventory

The unchanged declaration text retains the seven-owner expectations recorded in `non-author-signed-phase-expectations-36152f99.md`, blob `bae1b4dd3253e1eb11ea5dc93f2fe94fca7a7790`, SHA256 `be73ed269a1b75914538e57de97d2ed5288979bf834ae818a3958fedc65043fc`.

| Owner | Required heads | Required expanded definition bodies |
| --- | ---: | ---: |
| CompactPhase | 22 | 6 |
| MovingPhase | 22 | 4 |
| CompactNativeContinuity | 8 | 0 |
| MovingNativeContinuity | 8 | 0 |
| PaperReferences | 9 | 4 |
| PaperPhaseContract | 20 | 13 |
| EquationPredecessor | 7 | 2 |
| Total | 96 | 29 |

My full reread of PaperPhaseContract confirms 13 source definitions, three structures and one theorem; its three structure constructors supply the other three expected heads. The added open command introduces no declaration or required body.

The preserved source continues to express one physical covector and one phase fixed before all later neck parameters, actual normalization against the component derivative, a reference tube taken from the original family with its original radius, and whole-region pullback on the original weighted source. It retains the supplied weight, boundary planes, endpoints, family and source trace spaces.

The negative compact/moving constructions retain shift `id`; their positive counterparts retain `fun R ↦ -R`. The moving constructions still quantify over the original direction. All nine `PaperContinuation` branches remain in the predecessor, output and constructor definitions.

The predecessor remains only full-fibre readout naturality and original native-C0 gauge availability. It introduces neither `hFeatures` nor a desired phase conclusion as an input. The same-gauge output still uses the original gauge pulled back along the canonical later-ray inclusion and retains its native ball and native-map continuity clauses. The scalar functional remains nonzero and surjective with a closed codimension-one kernel; no Floer operator inverse or uniform neck estimate is added.

No mathematical mismatch with the previously reviewed paper-phase contract is introduced by this namespace repair. The repair itself requires no manuscript change. These conclusions concern source expectations, with successful elaboration still pending.

## Exact composition and protected sources

The integration candidate is `5192625bbbd7b4fbcc697c7ec855724b92cd1542`, tree `ae0dc2876be0a353b03bc6db879ffa5b79b327ab`. Its ordered parents are:

1. `eafe822db5c4db505e1b54c556369fbdcf2418e4`, tree `75c75766f1de97fe99cf9ef89f5638dfd5734c12`.
2. `22ae26adfe77c13985f3ca9af270aec517201d19`.

I performed full direct-parent Merkle comparisons for the primary helper and the integration candidate, and a complete tree comparison from the actual failed producer 0e2d to intermediate eafe. Equal subtree hashes preserve all unchanged descendants; every changed subtree was traversed. These comparisons used 29 unique nonrecursive tree reads over 17 changed subtree pairs, with no truncation. An additional tree read verified the new failure packet.

The primary changes exactly the PaperPhaseContract blob above. The integration first-parent delta is exactly:

- That same PaperPhaseContract blob.
- Added failure subtree `9928a57809a6eac5a3c4e914ae85d25a7f78fe8a` at `blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48413426335/`.
- Added report `reviews/non-author-main-local-cache-delta-8025fe6e.md` under the same dated prefix, blob `f1a9f18c4f3aa97436bc701dcc1eb440b794189a`.

The complete 0e2d-to-eafe delta consists of four added dated reports: the previous native-strip-qualification review, the independent primary-only preview review, and the JSON/Markdown primary-only landing review. No source or control changes occur in that interval. The separate main/cache and landing reviews are checked here for additive placement and exact blob identity; their independent subject-matter reviews are not repeated or adopted by this report.

The failure subtree contains exactly:

| File | Blob |
| --- | --- |
| README.md | `859bfada6ea2fe58ea6e7da3ce62f87f8ac295f2` |
| failure-summary.json | `e324620cf0dc09405dc0ed1568c57fb0708367ee` |
| job.log | `6867edfd8e6a3e97269a41c9d476e58039c5f907` |

I fetched these files and checked their tree entries. The saved job log is text-identical and UTF-8-byte-identical to my independent original tool fetch, with the complete-log SHA256 above. The summary binds the same failed producer and records the same 39 errors and incremental build events. No archive contents were inspected.

There are no other path, mode or deletion changes. The primary phase directory remains 36 entries and excludes the equation adapter and integration audit; the integration phase directory remains 38 entries. All other owned sources and all controls retain their first-parent bytes. In particular:

| Preserved file | Unchanged blob |
| --- | --- |
| CompactNativeContinuity.lean | `f0299f8ed94acfdbaa0316683c8af17be0919c9f` |
| MovingNativeContinuity.lean | `a9254119299e71023191ca38eba84690e2ac2e68` |
| CONTRACT.md | `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa` |
| Audit.lean | `d55f28b55dc63b84199402ab719f28422d5b1d13` |
| NativeCoreAudit.lean | `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` |
| EquationPredecessor.lean, integration only | `22858b72b688be4eac7aa305832b1b0740c0ab16` |
| EquationIntegrationAudit.lean, integration only | `38e006f9ea72a210ad29a00774e31a11a457f6d1` |

The unchanged subtrees also preserve contribution inventories, job controls, workflow/gate code, budgets, manuscript files and action-status files.

## Limits and next evidence

Source approval covers only these exact pins. The latest independently inspected run failed. Neither incremental native-module build is promoted to fresh acceptance. No claim is made that downstream EquationPredecessor or audit roots compiled.

No compiler, artifact verifier or cache mutation was run by this reviewer. No proof, shared control or active primary/integration/main ref was changed by this reviewer. Only this report is saved on the private review branch, with its previous report commit as sole parent; no peer or integration ancestry is imported.

The phase action and prerequisite equation-continuity action remain Open. The seven-owner 96-head/29-body expectation review is preserved, while complete fresh receipts, actual types and bodies, origins, allowed-axiom checks and full 265-head/57-body integration acceptance remain pending verified runtime evidence.
