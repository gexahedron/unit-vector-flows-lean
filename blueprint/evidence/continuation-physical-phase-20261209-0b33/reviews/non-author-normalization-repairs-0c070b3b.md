# Independent non-author review: four normalization proof repairs

Date: 2026-12-09 UTC  
Reviewer: final_contract_review, independent of both implementation authors  
Decision: **GO at source level for the exact two helpers, combined primary candidate and integration graft below.** Fresh full validation and independent runtime, transcript, artifact and original-contract acceptance remain pending.

## Exact sources and helpers

Both helpers have sole parent `595938bbfc4dc9d01c6a5c3fb968816d04fa3f05`, tree `649346250df5ae51ac3357348210c8271e24bf92`.

| Source in ContinuationPhysicalPhase | Helper commit | Previous blob | New blob |
| --- | --- | --- | --- |
| CompactPhase.lean | `18ae501c598a7f8a8830efb8c9d84f7642bcf3eb` | `59359dd2af2993fc3db23064c9a0e24415e8252a` | `4bc6dcc539e97b1ab5f389447cbb0adc3856c061` |
| MovingPhase.lean | `5416fe48e13bd13ca88842bd6fa3563f3dba31bc` | `8c4e2792ad489caaaa7d29bc97035dbed3dd94d4` | `906948ccfecbd605715368429d021553ab726ae8` |

I independently fetched the complete old/new sources and both helper diffs. Each helper changes exactly its one file. Reversing only the negative and positive normalized-field proof replacements reproduces each complete original file byte-for-byte.

Recomputed new-source SHA256 values:

- CompactPhase: `9ead7ee3582b2e64838f58196791d6e23f9f3820ab7f16e555e5e060d9f2ed49`.
- MovingPhase: `2f0b89026d5a99cad579b13f83c679f622a4d8420bca584e512d26c9d0984e37`.

## Actual terminal diagnostics

I fetched the terminal Actions job log directly for [run48379818451, job148574435716](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48379818451/job/148574435716), source `b93b76c69f34d302db11c8fab58d1b07c6cdd0cb`.

I then fetched the [durable copy](https://github.com/gexahedron/unit-vector-flows-lean/blob/22a62a58bf8dd50975c354d9ce4a84a161a4934a/blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48379818451/job.log), blob `6ffa94c45e20447d91fa91cb2c446ce12156bf6c`, and verified byte equality with the direct job response. Its independently recomputed SHA256 is `3fa542e0b97f2438b48e409648e820fb37ca222a752a52304158a9cd178adbcf`.

The log contains exactly four source diagnostics: CompactPhase at old lines84/211 and MovingPhase at old lines109/250. All four concern the normalization integral. The existing certificate uses negativeEndPoint or positiveEndPoint in the frame's point argument, while the target uses the literal subtraction shift. The cotangent smoothness fields are not among the failures.

NativePhaseContinuity built incrementally in this run. That observation does not establish a new complete strict fresh-root or audit acceptance result. The run's saved pack reports build_status failed, complete_fresh_receipts false and audit_inventory_corroborated false. The earlier namespace failures and their heartbeat cascades are absent from this log. I have not independently reviewed the uploaded artifact archive.

## Mathematical/source assessment

I inspected the actual unchanged signed shift declarations in CompactAlignment, blob `3593bcf67eae7096bf6325a0b75ab03f098d31b1`:

- `negativeEndPoint_eq_sub R z` identifies `z - (R, 0)` with `negativeEndPoint R z`.
- `positiveEndPoint_eq_sub R z` identifies `z - (-R, 0)` with `positiveEndPoint R z`.

Each repaired normalized field applies function extensionality to the corresponding existing identity. This gives equality of the complete point functions at the already selected reference neck R₀. Rewriting the existing hnorm or hJone certificate by that function equality changes only the spelling of the frame's point argument. The proof then returns that same normalization certificate.

The original scalar integrand is preserved: the same cutoff J.cutoff, same covector J.covector, same retained reference frame and same longitudinal derivative of the actual original component at z. The measure and integration domain are unchanged, and the value remains exactly one. No test, covector, chart, component, radius, neck or family is reselected or rescaled.

The sign matches the original reference data: the negative phase has parameter R₀ and uses subtraction by R₀; the positive phase has parameter -R₀ and uses subtraction by -R₀. The edits introduce no new analytic premise or geometric assertion.

All other bytes are preserved, including the centre and physical_covector_smooth fields, structure definitions, theorem statements, hypotheses, imports, instances, budgets, full-region pullbacks, literal weighted source functionals and continuity through the same supplied gauges. There is no new public head, replacement family, finite-dimensional Sobolev assumption or uniform inverse assertion.

## Combined primary candidate

I independently verified [candidate0c070b3b27c54d20a9cc7100c03f48070f520959](https://github.com/gexahedron/unit-vector-flows-lean/commit/0c070b3b27c54d20a9cc7100c03f48070f520959), tree `22d3e93776d3d261b0755ffbbe5408acee9a7c7e`.

Its ordered parents are:

1. `595938bbfc4dc9d01c6a5c3fb968816d04fa3f05`;
2. `18ae501c598a7f8a8830efb8c9d84f7642bcf3eb`;
3. `5416fe48e13bd13ca88842bd6fa3563f3dba31bc`.

Pruned Git-tree comparison against the first parent found exactly the two reviewed blob replacements above, both mode100644. Every other path, blob and mode is preserved, including the other31 implementation modules, both original audits, contract, manifests, gates, workflows, configuration, manuscript and evidence.

## Integration graft

I independently verified [integration36152f9966cc77f7e13be7c58d9f74af4312dcac](https://github.com/gexahedron/unit-vector-flows-lean/commit/36152f9966cc77f7e13be7c58d9f74af4312dcac), tree `d84c127cf9222a1a84374c1d20c5388f8c549704`.

Its ordered parents are `ae755568d987cdc90ea1cc045bd78437f838592b` and the combined primary candidate `0c070b3b27c54d20a9cc7100c03f48070f520959`. Pruned comparison with the first parent's tree `fbdedf6742d47d2950c781fdca7925f978d175a7` found exactly the same two reviewed replacements, with unchanged modes and no other path change.

Thus the bounded source review applies to both compositions. The common checking recipe, audit inventories and all predecessor/main source remain unchanged relative to their respective first parents.

## Review boundary

I authored no implementation. I did not edit source, manuscript, gates, manifests or workflows, move active refs, run a compiler or mutate a runtime/cache. This report preserves a source-level assessment and composition binding, not a successful primary or integration workflow result.

The exact repaired sources still require full fresh elaboration and independent review of actual public types, expanded bodies, origins, recursive axioms, source/output and dependency provenance, selected witnesses, original paper contract and complete artifacts. No strict accepted-root total or full-action acceptance is promoted by this report.
