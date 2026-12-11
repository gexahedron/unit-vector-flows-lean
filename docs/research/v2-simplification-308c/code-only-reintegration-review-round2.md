# Independent review of the proposed code-only PR166 update

**Reviewer:** open-work and native-adapter workstream, independently of the publisher. **Date:** 9 December 2026. **Main observed through the live GitHub ref:** `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.

## Decision

**The proposed bounded contribution is suitable for a code-only acceptance review.** It contains the same eight source-bound, successfully checked implementation modules and exhaustive audit, with an administrative update to the existing unique contribution manifest. Its primary mathematical action is the conditional retracted native-count endpoint and the algebra needed to use it. The original complete stage counts, weighted operators, base count and four actual one-sided retracts remain explicit hypotheses.

The generic retracted endpoint is the primary route. The two raw witness/endpoint modules supply compatibility and forgetful conversions. The abstract `Fin 4` cancellation and two rational-field modules are preserved optional supporting results from the already published and audited cohort; they add no prerequisite to the corrected generic/native route. Their inclusion does not accept a rational specialization bridge, native one-diagonal producer, outgoing endpoint gauge, compact regularity theorem or counted homotopy. The separate native, autonomous-weight and node-normalization contributions retain their separate PRs and evidence boundaries.

This is one bounded additive proof-reduction contribution, rather than a collection of unrelated geometric actions: its ownership is the existing eight-module v2 cohort and its conditional endpoint. The PR description and manifest must state that boundary. The verdict does not authorize bundling independent geometric conclusions into a blueprint record, changing the active route, or marking several unproved geometric inputs complete.

**The actual new merge commit has not yet been supplied for verification.** The finite allowlist and read-only verifier below make the intended tree concrete. The final tree must pass those checks before publication/merge gates are evaluated. This review does not publish or bypass any required gate.

## Exact permitted diff against the new main

The research publication is to reach main first as a separate documentation-only change. The subsequent PR166 code-only commit must be a merge with parents equal to public source head `bb021c49785c5666027b1675ad60deb9ff882394` and the exact latest main containing that research publication. Its tree must differ from that main in **exactly ten additions**:

| File under `JainFirst/Pairwise/` | Role | Required SHA256 |
|---|---|---|
| `RawStripExactness.lean` | Primitive and triangular algebra | `c7be99646baf624a155cdfe64d4bd95847db3167b16b80a671a8bc88091a9e51` |
| `RawFiniteStageCountEndpoint.lean` | Compatibility witness and forgetful conversions | `8c76ce02715d869232be24b7644efcc0f46dfe2c8ce9ceb3a4f20ea326da9663` |
| `RawGenericFiniteEndpoint.lean` | Compatibility generic endpoint | `be5720586a28af53fd9e40a2ce278dd06bb1e13e31b0f9a96296b1c501452f4d` |
| `RetractedEdgeComparison.lean` | Actual four-retract algebraic interface | `a6267e24181cae9dde99a3d579d43afd6ec438a76a2522c0ad34dca8e1602c91` |
| `RetractedFiniteStageCountEndpoint.lean` | Primary reduced generic endpoint | `ae5becdf28e9aed6b4c85a442ea43da68e00004a7bf101b35dd75ecb6f0d9b3a` |
| `OneDiagonalVertexCancellation.lean` | Optional abstract `Fin 4` supporting result | `68b2801675f5e29706c3e08fee82a1dce9125077311930a4303022d5686f9bc1` |
| `RationalGraphCirculation.lean` | Optional coefficient construction | `23010795de0585346a355eba22f2ca8bfce76c350e2a8d5712af7b90ce2341a8` |
| `RationalRetractedFiniteEndpoint.lean` | Optional rational endpoint instantiation | `0f565eee5f9331a34f7b8b1f1bb83d132f6f41eda668133a3acee55dbf9c829b` |
| `V2ProofReductionAudit.lean` | Exhaustive eight-origin audit | `49cac7a9ca25c10779f21006285aa263f83e295f2d721c21a47d2a96ed88c974` |

The tenth file is `ci/lean/contributions/v2-simplification-308c.json`. Its schema, action, ordered eight implementation roots and single audit root must equal the public source manifest. Only the `compilerAcceptance` field changes. The concrete reviewed candidate is [code-only-manifest-candidate-round2.json](code-only-manifest-candidate-round2.json), SHA256 `55f83925223df1958db2a8abec8d8c334dc1eb584b63e0017031506f1abb0206`.

All ten paths are absent from main `14389c1b…`; hence their expected status is addition. The current source bytes of the nine Lean files match the successful cohort exactly. The allowlist rejects changes to any paper, blueprint, other Lean source, configuration, workflow or common checker. In particular, the old active manuscript diff on PR166 must be absent relative to the new main; its proposed replacement and history are retained through the research publication instead.

The machine-readable path/hash contract is [code-only-reintegration-allowlist-round2.json](code-only-reintegration-allowlist-round2.json), SHA256 `3a6e9082fce3a5ee5de32f0c1336aecf8b8b48b27bdf1ba596bddcc5ab4e3815`.

## Existing validation satisfies the source-level review boundary

[Run 48352296043](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48352296043), attempt 1, job `148481773777`, completed successfully. The actual checkout was merge `93b58d22d318874db2b5f31f0f68dcb401e8adef`, combining `bb021c497…` with `b93f2127…`. The fresh direct Lean invocations used warnings as errors, one worker and the pinned toolchain for all eight implementations plus their audit.

The fresh audit output checks **116 declarations in eight owned modules and all 36 required public heads**. The audited source requires both direct public and `import all` imports, inspects private/generated declarations by original owner, verifies the expected kinds and public export of 23 theorems, ten definitions and three inductives, and recursively permits only `propext`, `Classical.choice`, and `Quot.sound`.

The source hashes in the CI plan match the actual checked merge, immutable public head, current source and the snapshots in the independent original-contract review. The common checker itself also remains unchanged. This establishes that the successful output belongs to the reviewed theorem bodies, rather than merely to similar declaration names.

The complete static import closure of the eight implementations and audit has **159 project source modules**. Every source in that closure is tracked and unchanged since the checked merge; the Lean/Lake configuration and package lock are unchanged as well. The import scan was additionally checked for nontrivial trailing tokens: every project import in this closure has the single-module form handled by the scanner. The full source/import map and configuration hashes are recorded in `docs/validation/v2-proof-reduction-hosted-48352296043/current-source-cone-binding.json`.

The prior independent source-contract review passes for the same eight module snapshots. Its old manuscript and route recommendations are historical; the present code-only review relies on its theorem-contract findings and exact source hashes. The separately reviewed corrected ledger governs the current proposed route and does not apply status changes.

The full hosted binary checkpoint was not downloaded and independently rehashed. The completed logs, actual audit output and exact source/pin equality are the evidence reviewed here; the report does not call them a reconstructed local run. The checkpoint URL, identity and advertised hashes remain preserved in the hosted-validation packet.

## Final candidate checks

[verify_code_only_reintegration_round2.py](verify_code_only_reintegration_round2.py) is read-only apart from an optional report file. It neither invokes Lean nor publishes anything. For an exact proposed merge it verifies the two parents, exact ten-path addition set, nine immutable Lean-source hashes, metadata-only manifest change, all 159 project sources/imports, and four configuration/checker hashes.

Use the exact new main and candidate commit IDs:

```bash
python3 docs/research/v2-simplification-308c/verify_code_only_reintegration_round2.py \
  --repo /path/to/checkout \
  --base MAIN_AFTER_RESEARCH_PUBLICATION \
  --candidate PROPOSED_CODE_ONLY_MERGE \
  --report /path/to/code-only-candidate-check.json
```

A successful result establishes source and tree equivalence for that precise commit. The publisher must still inspect any required branch, check and approval gates; a prior successful run or this verifier cannot override a required gate. If main changes within the 159-module dependency closure or the pins/checker change, the equivalence claim no longer applies and the verifier rejects the candidate.

No additional broad local rebuild is justified merely by the reviewed documentation and metadata changes. Any further compilation should address a concrete changed input or a required publication gate. No source-only or failed geometric adapter is admitted through this code-only action.
