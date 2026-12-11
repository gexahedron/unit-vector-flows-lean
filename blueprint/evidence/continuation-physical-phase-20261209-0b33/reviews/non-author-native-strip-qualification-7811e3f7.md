# Non-author source review: four observed strip qualifications

Date: 9 December 2026. Reviewer: `/root/independent_signed_phase_review`.

## Decision and scope

**Source GO** for primary helper `7811e3f787173a2f748e32bf850ab83c0057bea7` and its exact integration composition `0e2dbe9f13c0ee7ce0ffb13b9c59342b2d561656`. The repair selects the existing Floer strip domain at precisely four proof-local binders identified by the actual failed compiler run. Both complete source texts differ only by those four qualifications. This is source and composition approval; it supplies no successful compiler result, fresh receipt, artifact acceptance, or action promotion.

This report extends the bounded seven-owner expectation review in `non-author-signed-phase-expectations-36152f99.md` (blob `bae1b4dd3253e1eb11ea5dc93f2fe94fca7a7790`, SHA256 `be73ed269a1b75914538e57de97d2ed5288979bf834ae818a3958fedc65043fc`) and the namespace/composition reviews preserved in commits `700a5971f7660a229f1d0fadb536ef42d97c8cab` and `941a50eff18c63390c2eb5b7912dc7eaf883f421`. Its inventory remains 96 heads and 29 required expanded definition bodies across the seven owners. This round introduces no head or definition-body change.

## Actual failure evidence

I fetched the complete original GitHub job log and the run metadata independently. Run [48410176867](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48410176867), job `148683289675`, is completed with conclusion failure at source `e422929e8f5cdd655307041c5e68370f1b54d6d0`. The log is 127,194 UTF-8 bytes, 127,068 JavaScript characters and 1,035 newline-split entries, including the trailing empty entry. Its independently recomputed SHA256 is:

`fdfcd9934f5711c9f04427bf85b5cee9ae422e2c83a793878de8e27173f97c15`

Exactly four owned Lean errors occur:

| Owner | Positions in the failed source | Diagnostic |
| --- | --- | --- |
| CompactNativeContinuity | 84:30 and 253:30 | ambiguous `closedStrip` |
| MovingNativeContinuity | 107:30 and 284:30 | ambiguous `closedStrip` |

Each diagnostic lists `Pairwise.closedStrip` and `Floer.closedStrip` as alternatives. There are no owned Lean warnings and no deterministic heartbeat-timeout diagnostics. The log's generic final build-failed line is not an additional Lean source error. The earlier missing-coordinate cascades are absent. The log records `PaperReferences` built incrementally in 252 seconds at 21:42:19 UTC. That incremental event is not a fresh receipt or audit acceptance. The preserved summary reports job completion at 21:44:04 UTC.

I also fetched the saved integration `job.log` and compared its entire text to the original tool result. They are byte-identical after UTF-8 encoding and have the same independently recomputed hash.

## Exact primary repair

Primary helper:

- Commit: `7811e3f787173a2f748e32bf850ab83c0057bea7`.
- Tree: `4f0f1ff439127dfd6df702b5d5de36071fe4c86b`.
- Sole parent: `c3222ae0ee850c41b8d6eddec8f49650c4a966bc`, tree `5b84c9750909680f499a5ff54b7a389a03d1f9dc`.

All paths below are under `JainFirst/Unconditional/ContinuationPhysicalPhase/`.

| Owner | Old blob | New blob | New UTF-8 bytes |
| --- | --- | --- | ---: |
| CompactNativeContinuity.lean | `77a0c9df86bb36c911881552376b9deeab2725dc` | `f0299f8ed94acfdbaa0316683c8af17be0919c9f` | 19,959 |
| MovingNativeContinuity.lean | `e4529f75dfb9e546db516ad6f08934ed8c6a43bc` | `a9254119299e71023191ca38eba84690e2ac2e68` | 22,055 |

New source SHA256 values, independently recomputed from the complete fetched texts:

- CompactNativeContinuity: `d29da134e9c045d09e2ccb606ba7b0d917099245acd795481c82829dcd06abb1`.
- MovingNativeContinuity: `7261484339800c609023a57d75e964a11a6214dc9823743fe0b34ab37acca9f6`.

In each file, exactly two occurrences of

```lean
  have hz₀ : F.phase.anchor ∈ closedStrip :=
```

become

```lean
  have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
```

The occurrences are exactly the four failed line positions. I verified both directions over the complete files: applying the specified replacement twice reproduces each new file; reversing it reproduces each old file byte for byte. Each file grows by 32 UTF-8 bytes. Every other byte, including the following proof `Ioo_subset_Icc_self F.phase.anchor_mem.2`, is preserved. The Git commit records two additions and two deletions per file, with no other modified path.

## Why this is the correct domain

I read the generic native-alignment theorem in `NativeProbeContinuity.lean`, blob `e590a1fb678cdbfdef0f2bd94aa2cbbea4fa9262`, including its `continuousOn_alignment_of_native` statement and the probe proof. The file opens `JainFirst.Floer`; its parameter `hclosed : ∀ q, z q ∈ closedStrip` is used in the actual Floer native-value and source-probe route.

More decisively, I read `CompactAlignment.lean`, blob `3593bcf67eae7096bf6325a0b75ab03f098d31b1`. Its `negativeEndPoint_closed` and `positiveEndPoint_closed` explicitly take `hz : z ∈ Floer.closedStrip` and return membership in the same `Floer.closedStrip`. All four repaired local proofs pass their `hz₀` to these existing endpoint lemmas, and the associated end-tube comparisons use that same domain. The fully qualified `JainFirst.Floer.closedStrip` therefore names the already required constant. It introduces no new geometric assumption or alternative domain.

I read the surrounding proof in both signed sections of both native-continuity owners. The repair leaves the endpoint formulas, original anchor, native-alignment theorem, endpoint helper calls, tube comparisons, source probes and continuity proof steps intact. This is a source-based resolution of the reported ambiguity; successful elaboration remains for the next actual build.

## Seven-owner contract preservation

The complete-file comparisons and exact tree comparison preserve the original reviewed contract:

- The fixed physical covector and phase, their normalization and their quantifier order are unchanged.
- The original tube family, weight, endpoints, radius and full tube region are unchanged.
- The same gauge, parameter neighborhood, source equivalence and original native ball remain in the native-continuity hypotheses.
- Both negative and positive cases retain their original endpoint and phase-shift signs. The moving family keeps the same direction parameter.
- The all-nine-case paper assembly remains unchanged.
- No `hFeatures` or desired phase conclusion is added as a hypothesis. The older explicitly conditional helper signatures and the final native-C0 route retain their previously reviewed distinction.
- The scalar nonzero-functional/surjectivity and codimension-one boundary remains unchanged. No Floer operator inverse or uniform neck estimate is claimed by this repair.
- All declaration headers, imports, namespace commands, compiler budgets and all proof text other than these four local type qualifications are preserved.
- `PaperPhaseContract` and `EquationPredecessor` are untouched; this round makes no preventive edits to consumers without diagnostics.

The prior 96-head/29-body expectation list therefore remains applicable. This assertion concerns preserved source expectations; it is not an assertion that the failed previous source had accepted elaborated types or proof terms.

## Exact integration composition

Integration candidate:

- Commit: `0e2dbe9f13c0ee7ce0ffb13b9c59342b2d561656`.
- Tree: `3531c203426945cbd00499b714f5272b032bbb5b`.
- Ordered parents: `f986da545c8c51bf201d8f30fed4bd8d70852fa9`, then `7811e3f787173a2f748e32bf850ab83c0057bea7`.
- First-parent tree: `e726c2dd94693c90c6bc497499d3564df398967b`.

I performed full direct-parent Merkle comparisons for the primary helper and the integration candidate, traversing every changed subtree and using equal tree hashes to preserve unchanged subtrees. I also compared the actual failed source e422 to the evidence-only intermediate f986. These three comparisons used 28 unique nonrecursive tree reads across 16 changed subtree pairs; no tree result was truncated. An additional tree read checked the new failure-packet entries.

The primary delta is exactly the two reviewed source blobs. The integration delta is exactly those same two source blobs plus the added subtree:

`blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48410176867/`

Its tree is `7cd47815e43246f991b5b23c42318210440634d5`, with exactly:

| Path | Blob |
| --- | --- |
| README.md | `b75905e39f3db13d2b5667bdeb4254eb6764cd7a` |
| failure-summary.json | `7448a1119d5495033a55600d2a0e1cd9ff054cd7` |
| job.log | `c5094eedbca6626b3113fa305b3855e931ad193a` |

These entries match failure-packet helper `a501523cd5c8754ea01398d2c44724549883cedb`. I read the README and summary and checked the full saved terminal log as described above. No artifact archive was inspected.

The e422-to-f986 comparison finds only three added dated reports: the earlier independent namespace-composition report and the two recovered source-graph review files. It finds no source or control change. This report checks their additive placement; it does not independently repeat or adopt the separate source-graph review.

There are no other direct-parent deltas, deletions, mode changes, imports or budget changes. All protected controls, contribution inventories, workflow/gate code, manuscript files and action-status files retain their first-parent bytes.

The phase primary directory remains 36 entries and excludes `EquationPredecessor.lean` and `EquationIntegrationAudit.lean`. The integration directory remains 38 entries. In both appropriate trees the protected source blobs remain:

| File | Unchanged blob |
| --- | --- |
| CompactPhase.lean | `4bc6dcc539e97b1ab5f389447cbb0adc3856c061` |
| MovingPhase.lean | `906948ccfecbd605715368429d021553ab726ae8` |
| PaperReferences.lean | `73872f7c99db1627ef05c0d9b9586c24a417af87` |
| PaperPhaseContract.lean | `8c9e9744541db6b7852aefee8445fbfc108b19b6` |
| CONTRACT.md | `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa` |
| Audit.lean | `d55f28b55dc63b84199402ab719f28422d5b1d13` |
| NativeCoreAudit.lean | `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` |
| EquationPredecessor.lean (integration only) | `22858b72b688be4eac7aa305832b1b0740c0ab16` |
| EquationIntegrationAudit.lean (integration only) | `38e006f9ea72a210ad29a00774e31a11a457f6d1` |

## Acceptance boundary

The narrow source repair and exact composition are approved for the next build. No mathematical mismatch with the previously reviewed paper-phase contract is introduced by these four qualifications. No manuscript change is needed for this name-resolution repair.

No compiler was run by this reviewer. No existing source/control/active primary/integration/main ref was changed by this reviewer. The only reviewer mutation is this dated report on the separate review branch. No peer raw artifact was accessed or published, and this review branch acquires no peer or integration ancestry.

The primary phase action and prerequisite equation-continuity action remain Open. The latest observed producer failed. Complete fresh receipts, all 265 integration heads, all 57 required expanded bodies, declaration origins and the allowed-axiom checks remain pending actual verified evidence. This reviewer retains its bounded 96-head/29-body responsibility; other owners and global provenance retain their separate reviewers.
