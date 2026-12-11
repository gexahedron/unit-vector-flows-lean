# Independent composition review of the three native namespace repairs

Reviewer: `/root/independent_signed_phase_review`, non-author of the Lean repairs and the two composition commits. Date: 2026-12-09.

**Verdict: bounded source-composition GO.** The two pinned compositions contain exactly the reviewed source deltas and the specified evidence additions. This is not compiler, artifact, complete-transcript or full-action acceptance.

## Exact commits and ordered parents

Primary candidate `c3222ae0ee850c41b8d6eddec8f49650c4a966bc`, tree `5b84c9750909680f499a5ff54b7a389a03d1f9dc`, has these exact ordered parents:

1. `0c070b3b27c54d20a9cc7100c03f48070f520959`
2. `a1d4f09d14fa4e19b86333e1dab518a63cf60873`
3. `c7e588e43a910231500d666bc4e3caccd6cc40fd`
4. `ae20d9aaf0ab06bcf0ad3d50436ccb82108524d4`

Each added helper parent has the same sole parent `0c070b3b`; this composition adds no peer parent. The direct-parent primary comparison uses tree `22d3e93776d3d261b0755ffbbe5408acee9a7c7e`.

Integration candidate `e422929e8f5cdd655307041c5e68370f1b54d6d0`, tree `782a69147e0a2ed937ee3e545b624e8c7e6fb8a9`, has these exact ordered parents:

1. `09e993bc4a1b0eeb201548078fd9eb9fd929d8e4`
2. `c3222ae0ee850c41b8d6eddec8f49650c4a966bc`

The direct integration parent has tree `586f31b728deb620faed2e2d19b6b069ccf94168`. Its existing peer adapter and ancestry remain confined to that separate integration; this report does not authorize merging the integration wholesale.

## Full direct-parent tree comparison

I independently fetched both commit descriptions, their parent identities and the complete direct-parent tree changes. A separate comparison traversed every differing shallow subtree pair, pruning only identical Git hashes and checking modes/types as well as blob hashes. It inspected **12 differing subtree pairs / 24 Git trees**. None of the tree responses was truncated.

The primary tree differs from its first parent in exactly three files. The integration tree contains exactly the same three source changes, plus the two evidence entries described below. There are no deletions, mode changes or other changed paths.

All source paths below have prefix `JainFirst/Unconditional/ContinuationPhysicalPhase/`.

| Source | Old blob | New blob, identical in both candidates |
| --- | --- | --- |
| CompactNativeContinuity.lean | `23c51bca8d04ed3657701a6f0ac5c10a2471151b` | `77a0c9df86bb36c911881552376b9deeab2725dc` |
| MovingNativeContinuity.lean | `9d869727fc58e2ba9c48b094969036ba3bdb91e4` | `e4529f75dfb9e546db516ad6f08934ed8c6a43bc` |
| PaperReferences.lean | `fe01e80745041fb290bda24cd3c9f73acac4c663` | `73872f7c99db1627ef05c0d9b9586c24a417af87` |

These are exactly the individually reviewed helpers. Each inserts one `open JainFirst.Unconditional.ContinuationBreakingPreglue` line. Removing that line recovers its original source byte for byte, as recorded in the [three-file review](https://github.com/gexahedron/unit-vector-flows-lean/blob/700a5971f7660a229f1d0fadb536ef42d97c8cab/blueprint/evidence/continuation-physical-phase-20261209-0b33/reviews/non-author-observed-native-namespace-repairs-0c070b3b.md). Imports, written declarations, proof/definition bodies and budgets are unchanged.

## Exact evidence additions in integration only

The first added entry is the directory `blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48385637495`, exact tree **`993065ee9e5f7970883c779a9ade64a2dd225dbb`**. I independently compared all of its entries against the saved failure packet at `06e389911c16bea7604af64b892716b37626573d`:

| File | Exact blob |
| --- | --- |
| failure-summary.json | `02efd4f9d8d5488f9dc4ed68539786d394ddc4fa` |
| job.log | `0ca04ea6abe36ed82139a9b7a967fb21b4966752` |
| README.md | `e560422fd9e8fa79e45ad27f072d6ae2968ba73f` |

The original terminal job log was independently fetched and hashed during the preceding repair review; the saved log is byte-identical, at 154507 UTF-8 bytes and SHA256 `6e20f22f6b3ebd0ddd39cf2571266eecabad9b1fdc8be76ddbb340664d0aa8d8`. This packet records the failed source `36152f99` and incremental progress; it is not successful proof evidence for either new candidate.

The second addition is `reviews/non-author-observed-native-namespace-repairs-0c070b3b.md` under the same dated evidence prefix, exact blob **`7b6f887ae1b980d3a9443aa6b502df1a6e83bdba`**. It matches this reviewer's saved source-review report. No integration recipe or new verifier workflow/tool is added.

## Protected sources and controls

The primary phase directory still has exactly 36 files: 33 implementation owners, Audit, NativeCoreAudit and CONTRACT. It contains no EquationPredecessor or EquationIntegrationAudit. The separate integration directory has 38 files, retaining those two extra integration-only files.

The following original contract, audits and adapter have their exact previously pinned blobs:

| File | Unchanged blob |
| --- | --- |
| Audit.lean | `d55f28b55dc63b84199402ab719f28422d5b1d13` |
| CONTRACT.md | `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa` |
| EquationIntegrationAudit.lean | `38e006f9ea72a210ad29a00774e31a11a457f6d1` |
| EquationPredecessor.lean | `22858b72b688be4eac7aa305832b1b0740c0ab16` |
| NativeCoreAudit.lean | `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` |

The full-tree comparison leaves every common gate, existing workflow, evidence helper, contribution manifest, immutable inventory, Lean/lake/toolchain configuration and peer source unchanged. In particular, PaperPhaseContract and EquationPredecessor receive no preventive repair. The source-only namespace additions introduce no import or declaration, so the existing declared audit census remains unchanged: primary 33 owners / 258 heads / 55 bodies; separate integration 34 owners / 265 heads / 57 bodies.

The seven-owner expectations remain 96 public heads and 29 expanded bodies with the three new source bindings above. Actual elaborated types cannot be inferred merely from unchanged source text after an earlier failed elaboration; the next complete transcript still requires independent review.

## Mathematical and acceptance boundary

The repairs preserve the fixed physical covector/reference phase, original signed shifts, same retained family/weight/endpoints/trace planes/norms/full radius, whole-region phase pullback, original gauge and native source ball, both moving directions and all nine paper cases. They add no phase conclusion, feature-continuity assumption, substitute family or Floer inverse assertion.

This source-composition GO permits checking exactly the pinned integration candidate. It does not predict that its remaining consumers compile. Fresh roots, complete type/body/origin/recursive-axiom audit, original-artifact and source/input/output review, and full original-contract acceptance remain pending. Any separately required CI gate remains applicable.

The original phase action and its equation-continuity prerequisite remain Open. The primary deduction and separate peer-dependent adapter retain their existing landing boundary. No peer raw archive, settings, blueprint status or manuscript is changed.

Only this report is added on the reviewer's private branch. It changes no implementation, active integration/primary/main ref, gate, budget or acceptance record.
